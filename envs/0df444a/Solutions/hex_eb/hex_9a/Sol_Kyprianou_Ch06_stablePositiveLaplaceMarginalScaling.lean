-- Prove2me | solution 1 for Kyprianou.Ch06.stablePositiveLaplaceMarginalScaling
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:32:35.546482+00:00
-- url     : https://prove2.me/submissions/16afbb17-5b5b-4b52-a2f6-b51208162468

import Theorems.hex_4f.hex_b1.Thm_AvramDividend_Classical_measure_eq_of_pos_mgf_on_ray
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    ∀ t : NNReal, 0 < t →
      P.map (X t) = P.map (fun w => ((t : Real) ^ (1 / alpha)) * X 1 w) := by
  intro t ht
  let c : ℝ := (t : ℝ) ^ (1 / alpha)
  have htr : 0 < (t : ℝ) := by exact_mod_cast ht
  have hc : 0 < c := Real.rpow_pos_of_pos htr _
  have hcpow : c ^ alpha = (t : ℝ) := by
    dsimp [c]
    rw [← Real.rpow_mul htr.le]
    have ha : alpha ≠ 0 := by linarith [hAlpha.1]
    rw [show 1 / alpha * alpha = 1 by field_simp, Real.rpow_one]
  have hInt (u : NNReal) (s : ℝ) (hs : 0 ≤ s) :
      Integrable (fun w => Real.exp (s * X u w)) P := by
    by_contra h
    have hz := integral_undef h
    rw [hStable u s hs] at hz
    exact (Real.exp_ne_zero _ ) hz
  have hm1 : Measurable (X t) := hX.1 t
  have hm2 : Measurable (fun w => c * X 1 w) := measurable_const.mul (hX.1 1)
  let _ : IsProbabilityMeasure (P.map (X t)) := Measure.isProbabilityMeasure_map hm1.aemeasurable
  let _ : IsProbabilityMeasure (P.map (fun w => c * X 1 w)) :=
    Measure.isProbabilityMeasure_map hm2.aemeasurable
  apply AvramDividend.Classical.measure_eq_of_pos_mgf_on_ray
  · intro s hs
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (s * x)) (P.map (X t))) hm1.aemeasurable).mpr
    exact hInt t s hs.le
  · intro s hs
    apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (s * x)) (P.map (fun w => c * X 1 w))) hm2.aemeasurable).mpr
    change Integrable (fun w => Real.exp (s * (c * X 1 w))) P
    simpa only [mul_assoc] using hInt 1 (s * c) (mul_nonneg hs.le hc.le)
  · intro s hs
    rw [integral_map hm1.aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (s * x)) (P.map (X t)))]
    rw [integral_map hm2.aemeasurable (by fun_prop : AEStronglyMeasurable
      (fun x : ℝ => Real.exp (s * x)) (P.map (fun w => c * X 1 w)))]
    simp only [← mul_assoc]
    rw [hStable t s hs.le, hStable 1 (s*c) (mul_nonneg hs.le hc.le)]
    rw [Real.mul_rpow hs.le hc.le, hcpow]
    simp [mul_comm]
