-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.killed_halfline_density_exponential_integral
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:48:10.10965+00:00
-- url     : https://prove2.me/submissions/e6bf3f70-0f11-43a7-8c84-1524a91c0e56

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
open Set MeasureTheory Filter
open scoped ENNReal

/-- Exponential test of the half-line killed density, inside the root's convergence strip. -/
theorem solution (W : ℝ → ℝ) (c φ x : ℝ) (hx : 0 ≤ x) (hcφ : c < φ)
    (hWm : Measurable W) (hW0 : ∀ y < 0, W y = 0)
    (hWc : ContinuousOn W (Ici 0))
    (hn : ∀ y ≥ 0, 0 ≤ Real.exp (-φ*y)*W x-W (x-y))
    (U : Measure ℝ) (hU : U = (volume.restrict (Ici (0 : ℝ))).withDensity
      (fun y => ENNReal.ofReal (Real.exp (-φ*y)*W x-W (x-y)))) :
    Integrable (fun y => Real.exp (c*y)) U ∧
      (∫ y, Real.exp (c*y) ∂U) = W x / (φ-c) -
        Real.exp (c*x) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W y := by
  let ν := volume.restrict (Ici (0 : ℝ))
  let D (y : ℝ) := Real.exp (-φ*y)*W x-W (x-y)
  let f (y : ℝ) := Real.exp (c*y)
  let A (y : ℝ) := W x * Real.exp ((c-φ)*y)
  let B (y : ℝ) := Real.exp (c*y)*W (x-y)
  have hDm : Measurable D := (((measurable_const.mul measurable_id).exp).mul measurable_const).sub
    (hWm.comp (measurable_const.sub measurable_id))
  have hAm : Integrable A ν := by
    rw [show Integrable A ν ↔ IntegrableOn A (Ioi (0 : ℝ)) volume from integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_exp_mul_Ioi (sub_neg.mpr hcφ) 0).const_mul _
  have hB0 (y : ℝ) (hy : x < y) : B y = 0 := by simp [B,hW0 _ (sub_neg.mpr hy)]
  have hBc : ContinuousOn B (Icc 0 x) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hWc.comp (continuous_const.sub continuous_id).continuousOn ?_)
    exact fun y hy => sub_nonneg.mpr hy.2
  have hBI : IntegrableOn B (Icc 0 x) volume := hBc.integrableOn_compact isCompact_Icc
  have hBR : (Icc (0 : ℝ) x).indicator B =ᵐ[ν] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with y hy
    by_cases hb : y ≤ x
    · exact indicator_of_mem (show y ∈ Icc (0 : ℝ) x from ⟨hy,hb⟩) _
    · rw [indicator_of_notMem (fun h : y ∈ Icc (0 : ℝ) x => hb h.2),hB0 _ (lt_of_not_ge hb)]
  have hBν : Integrable B ν := by
    refine ((hBI.integrable_indicator measurableSet_Icc).mono_measure (show ν ≤ volume from Measure.restrict_le_self)).congr hBR
  have hBv : (∫ y, B y ∂ν) = ∫ y in (0 : ℝ)..x, B y := by
    rw [← integral_congr_ae hBR, integral_indicator measurableSet_Icc]
    change (∫ y, B y ∂(volume.restrict (Ici (0:ℝ))).restrict (Icc 0 x)) = _
    rw [Measure.restrict_restrict_of_subset Icc_subset_Ici_self, intervalIntegral.integral_of_le hx]
    exact integral_Icc_eq_integral_Ioc
  have hBr : (∫ y in (0 : ℝ)..x, B y) =
      Real.exp (c*x) * ∫ y in (0 : ℝ)..x, Real.exp (-c*y)*W y := by
    let g (y : ℝ) := Real.exp (-c*y)*W y
    have hb (s : ℝ) : B s = Real.exp (c*x)*g (x-s) := by
      dsimp [B,g]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    simp_rw [hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left]
    simp only [sub_self, sub_zero, g]
  have hDA (y : ℝ) : D y * f y = A y - B y := by
    dsimp [D,f,A,B]
    have he : Real.exp ((c-φ)*y) = Real.exp (-φ*y)*Real.exp (c*y) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  have hDInt : Integrable (fun y => D y * f y) ν :=
    (hAm.sub hBν).congr (Eventually.of_forall fun y => (hDA y).symm)
  have hN : ∀ᵐ y ∂ν, (ENNReal.ofReal (D y)).toReal = D y :=
    (ae_restrict_mem measurableSet_Ici).mono fun y hy => ENNReal.toReal_ofReal (hn y hy)
  have hDReal : ∀ᵐ y ∂ν, D y * f y = (ENNReal.ofReal (D y)).toReal • f y :=
    hN.mono fun y h => by rw [h,smul_eq_mul]
  change Integrable f U ∧ _
  rw [hU]
  refine ⟨(integrable_withDensity_iff_integrable_smul' hDm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mpr (hDInt.congr hDReal),?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hDm.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  change (∫ y, (ENNReal.ofReal (D y)).toReal • f y ∂ν) = _
  rw [← integral_congr_ae hDReal, integral_congr_ae (Eventually.of_forall hDA), integral_sub hAm hBν, hBv, hBr]
  congr 1
  change (∫ y in Ici (0 : ℝ), W x * Real.exp ((c-φ)*y)) = _
  rw [integral_Ici_eq_integral_Ioi, integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hcφ)]
  simp only [mul_zero, Real.exp_zero, neg_div, one_div, div_eq_mul_inv]
  rw [neg_one_mul, ← inv_neg, neg_sub]
