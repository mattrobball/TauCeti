/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Strip.Jet
import TauCeti.MeasureTheory.Integral.Exp.Decay
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Exponential weights on the strip

The weight `e^{-a |s|}`, for `a > 0`, has finite `Lᵖ` seminorm on the strip `ℝ × [0, 1]` for
every `p` (`TauCeti.StripSobolev.memLp_exp_neg_mul_abs_fst`). Since translation in the `s`
direction preserves the strip measure, so do its translates `e^{-a |s ± R|}`, with an `Lᵖ` norm
that does not depend on `R`. Hence functions `F_k` bounded, for every `δ > 0` and eventually in
`k`, by `δ` times the two bumps `e^{-a |s + R_k|} + e^{-a |s - R_k|}` eventually have finite `Lᵖ`
seminorm and tend to zero in it,
however the centres `±R_k` move (`TauCeti.StripSobolev.eventually_memLp_and_tendsto_eLpNorm_of_le`).
This is how pointwise exponential bounds near a broken trajectory, whose two levels sit at
`s = ∓R_k`, become `Lᵖ` bounds.
-/

public section

open Filter Set Topology MeasureTheory Real
open scoped ENNReal

namespace TauCeti.StripSobolev

/-- The weight `e^{-a |s|}` has finite `Lᵖ` seminorm on the strip `ℝ × [0, 1]` for every `p`
when `a > 0`. For `p ≠ 0` this is membership in `Lᵖ`. -/
theorem memLp_exp_neg_mul_abs_fst {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞) :
    eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure < ∞ := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact (eLpNorm_exponent_zero (by fun_prop : Continuous fun z : ℝ × ℝ ↦
      exp (-(a * |z.1|))).aestronglyMeasurable).trans_lt ENNReal.zero_lt_top
  rw [← memLp_iff_eLpNorm_of_ne_zero hp, stripMeasure_eq_prod]
  exact ((memLp_iff_eLpNorm_of_ne_zero hp).2 (memLp_exp_neg_mul_abs ha p)).comp_fst _

/-- **`Lᵖ` bounds by two exponential bumps.** Let `F_k` be functions on the strip such that for
every `δ > 0`, eventually `‖F_k‖ ≤ δ (e^{-a |s + R_k|} + e^{-a |s - R_k|})` on the strip. Then
`F_k` eventually has finite `Lᵖ` seminorm (for `p ≠ 0`, it lies in `Lᵖ`), and its `Lᵖ` norm tends
to zero: by translation invariance of the strip measure, the two bumps have an `Lᵖ` norm
independent of `R_k`. -/
theorem eventually_memLp_and_tendsto_eLpNorm_of_le {E ι : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {F : ι → ℝ × ℝ → E} {R : ι → ℝ} {a : ℝ} (ha : 0 < a) (p : ℝ≥0∞)
    (hF : ∀ k, AEStronglyMeasurable (F k) stripMeasure)
    (h : ∀ δ > 0, ∀ᶠ k in l, ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ‖F k z‖ ≤ δ * (exp (-(a * |z.1 + R k|)) + exp (-(a * |z.1 - R k|)))) :
    (∀ᶠ k in l, eLpNorm (F k) p stripMeasure < ∞) ∧
      Tendsto (fun k ↦ eLpNorm (F k) p stripMeasure) l (𝓝 0) := by
  have hh := memLp_exp_neg_mul_abs_fst ha p
  -- The translate of the weight by `c` along the strip has the same `Lᵖ` norm as the weight.
  have htr (c : ℝ) : eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) p stripMeasure =
      eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure :=
    eLpNorm_comp_measurePreserving (aestronglyMeasurable_of_eLpNorm_lt_top hh)
      (measurePreserving_add_strip c)
  set G : ℝ → ℝ × ℝ → ℝ := fun c z ↦ exp (-(a * |z.1 + c|)) + exp (-(a * |z.1 - c|))
  have hG (c : ℝ) : G c = (fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + c|))) +
      fun z : ℝ × ℝ ↦ exp (-(a * |z.1 + -c|)) := by
    funext z
    simp [G, sub_eq_add_neg]
  set N := eLpNorm (fun z : ℝ × ℝ ↦ exp (-(a * |z.1|))) p stripMeasure
  have hGn (c : ℝ) : eLpNorm (G c) p stripMeasure ≤ ENNReal.LpAddConst p * (N + N) := by
    rw [hG]
    refine (eLpNorm_add_le' p).trans_eq ?_
    rw [htr c, htr (-c)]
  have hstrip : ∀ᵐ z ∂stripMeasure, z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 :=
    ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)
  have hA : ENNReal.LpAddConst p * (N + N) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.LpAddConst_lt_top p).ne (ENNReal.add_ne_top.2 ⟨hh.ne, hh.ne⟩)
  refine ⟨(h 1 one_pos).mono fun k hk ↦ (eLpNorm_mono_ae_real (hF k)
      (hstrip.mono fun z hz ↦ ?_)).trans_lt ((hGn (R k)).trans_lt hA.lt_top),
    ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_⟩
  · simpa using hk z hz
  obtain ⟨c, hc, hcε⟩ := ENNReal.exists_pos_mul_lt hA hε.ne'
  have hc1 : min c 1 ≠ ∞ := (min_le_right _ _).trans_lt ENNReal.one_lt_top |>.ne
  have hδ : 0 < (min c 1).toReal := ENNReal.toReal_pos (lt_min hc one_pos).ne' hc1
  filter_upwards [h _ hδ] with k hk
  calc eLpNorm (F k) p stripMeasure ≤ eLpNorm ((min c 1).toReal • G (R k)) p stripMeasure :=
        eLpNorm_mono_ae_real (hF k) (hstrip.mono fun z hz ↦ hk z hz)
    _ = ENNReal.ofReal (min c 1).toReal * eLpNorm (G (R k)) p stripMeasure := by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hδ.le]
    _ ≤ c * (ENNReal.LpAddConst p * (N + N)) := by
        rw [ENNReal.ofReal_toReal hc1]
        exact mul_le_mul' (min_le_left _ _) (hGn _)
    _ ≤ ε := hcε.le

end TauCeti.StripSobolev
