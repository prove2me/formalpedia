-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.chooseScaleDampingWithHalfMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:22:15.548392+00:00
-- url     : https://prove2.me/submissions/51992f6b-1cd1-48e6-a16f-215334922595

import Theorems.hex_05.hex_34.Thm_Kyprianou_Ch08_StageB_discountedScaleCausalSubcriticalTailV1
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped Topology

private theorem positiveHalflineWeightedMassTendstoZeroV1
    (K : ℝ → ℝ) (a : ℝ) (hKm : Measurable K)
    (hK : ∀ y > 0, 0 ≤ K y)
    (ha : IntegrableOn (fun y : ℝ => Real.exp (-(a * y)) * K y) (Ioi 0) volume) :
    Tendsto (fun θ : ℝ => ∫ y in Ioi (0 : ℝ), Real.exp (-(θ * y)) * K y)
      atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hm (θ : ℝ) : Measurable (fun y : ℝ => Real.exp (-(θ * y)) * K y) :=
    ((measurable_const.mul measurable_id).neg.exp).mul hKm
  have hb : ∀ᶠ θ : ℝ in atTop, ∀ᵐ y ∂μ,
      ‖Real.exp (-(θ * y)) * K y‖ ≤ Real.exp (-(a * y)) * K y := by
    filter_upwards [eventually_ge_atTop a] with θ hθ
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hK y hy))]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hθ hy.le))) (hK y hy)
  have hlim : ∀ᵐ y ∂μ, Tendsto (fun θ : ℝ => Real.exp (-(θ * y)) * K y) atTop
      (𝓝 ((0 : ℝ → ℝ) y)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hβ : Tendsto (fun θ : ℝ => -(θ * y)) atTop atBot := by
      simpa only [mul_neg, id_eq] using (tendsto_mul_const_atBot_of_neg (neg_neg_of_pos hy')).2
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
    simpa only [Function.comp_apply, Pi.zero_apply, zero_mul] using (Real.tendsto_exp_atBot.comp hβ).mul_const (K y)
  simpa only [Pi.zero_apply, integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence
      (μ := μ) (fun y : ℝ => Real.exp (-(a * y)) * K y)
      (Eventually.of_forall fun θ : ℝ => (hm θ).aestronglyMeasurable) hb ha hlim)

open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (q : ℝ) (hq : 0 ≤ q) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    ∃ θ : ℝ, 0 < θ ∧ Phi ψ q < θ ∧ 0 < d ∧
      (∫ x, (Ioi (0 : ℝ)).indicator
        (fun y => d⁻¹ * (Real.exp (-θ*y) * (K y + q))) x) < (1 : ℝ)/2 := by
  dsimp only
  let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
  let K := descendingJumpTail D.triplet.levyMeasure
  let a := max 0 (Phi ψ q) + 1
  have ha : 0 < a := by dsimp [a]; linarith [le_max_left (0 : ℝ) (Phi ψ q)]
  have hΦa : Phi ψ q < a := by dsimp [a]; linarith [le_max_right (0 : ℝ) (Phi ψ q)]
  have hd : 0 < d := (discountedScaleCausalSubcriticalTailV1 Ω P D ψ hψ hBV q a hq ha hΦa).1
  have hmK : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro x y hxy
    exact measure_mono (Iio_subset_Iio (neg_le_neg hxy))
  let k := fun x => K x + q
  have hkm : Measurable k := hmK.add measurable_const
  have hk0 (x : ℝ) (_ : 0 < x) : 0 ≤ k x := add_nonneg ENNReal.toReal_nonneg hq
  have hI : IntegrableOn (fun y : ℝ => Real.exp (-(a*y)) * k y) (Ioi 0) volume := by
    have hK := (sourceBVNormalizedTailV1 Ω P D hBV a ha).1
    have he : IntegrableOn (fun y : ℝ => Real.exp (-(a*y))) (Ioi 0) volume := by
      simpa only [neg_mul] using (integrableOn_exp_mul_Ioi (a := -a) (neg_lt_zero.mpr ha) 0)
    have hAdd := hK.add (he.const_mul q)
    change IntegrableOn (fun y : ℝ =>
      Real.exp (-(a*y)) * descendingJumpTail D.triplet.levyMeasure y +
        q * Real.exp (-(a*y))) (Ioi 0) volume at hAdd
    simpa only [k, K, mul_add, mul_comm q] using hAdd
  have ht := positiveHalflineWeightedMassTendstoZeroV1 k a hkm hk0 hI
  have hsmall := ht.eventually (Iio_mem_nhds (half_pos hd))
  obtain ⟨θ, hθa, hθM⟩ := ((eventually_gt_atTop a).and hsmall).exists
  refine ⟨θ, ha.trans hθa, hΦa.trans hθa, hd, ?_⟩
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, ← div_eq_inv_mul]
  apply (div_lt_iff₀ hd).2
  simpa only [k, neg_mul, one_div, inv_mul_eq_div] using hθM
