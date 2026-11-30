-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.expWeightFiniteENN
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:01:00.712635+00:00
-- url     : https://prove2.me/submissions/02f15251-0206-46ed-8e21-10ceccb13d30

import Mathlib
import Theorems.hex_ad.hex_7b.Thm_Kyprianou_Ch05_WorkerF_expWeightPrimitive
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false


/-- Integral of a positive exponential weight on a finite positive interval. -/
theorem solution (b z : ℝ)
    (hb : 0 < b) (hz : 0 < z) :
    (∫⁻ v in Ioo (0 : ℝ) z, ENNReal.ofReal (b * Real.exp (-b*v))) =
      ENNReal.ofReal (1-Real.exp (-b*z)) := by
  have hc : Continuous (fun v : ℝ => b * Real.exp (-b*v)) := by fun_prop
  have hi : IntegrableOn (fun v : ℝ => b * Real.exp (-b*v)) (Ioo 0 z) :=
    (hc.intervalIntegrable 0 z).1.mono_set Ioo_subset_Ioc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) z)]
      (fun v : ℝ => b * Real.exp (-b*v)) :=
    Eventually.of_forall fun v => mul_nonneg hb.le (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hz.le,
    Kyprianou.Ch05.WorkerF.expWeightPrimitive b z hb]
