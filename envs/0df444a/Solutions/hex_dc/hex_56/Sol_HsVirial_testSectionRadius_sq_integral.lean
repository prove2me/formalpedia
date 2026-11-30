-- Prove2me | solution 1 for HsVirial.testSectionRadius_sq_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:53:20.892207+00:00
-- url     : https://prove2.me/submissions/12373916-888f-4fb0-8495-0506a84ca814

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_6e.hex_0c.Thm_HsVirial_testSectionRadius_sq_eq_piecewise

set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∫ t : ℝ, testSectionRadius s t ^ 2) =
      (∫ t in (s - 1)..(s / 2), 1 - (t - s) ^ 2) +
      (∫ t in (s / 2)..1, 1 - t ^ 2) := by
  let f₀ : ℝ → ℝ := (Ioc (s - 1) (s / 2)).indicator
    (fun t => 1 - (t - s) ^ 2)
  let f₁ : ℝ → ℝ := (Ioc (s / 2) 1).indicator
    (fun t => 1 - t ^ 2)
  have hf₀ : Integrable f₀ := by
    apply (Continuous.continuousOn (by fun_prop :
      Continuous (fun t : ℝ => 1 - (t - s) ^ 2))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self |>.integrable_indicator
    exact measurableSet_Ioc
  have hf₁ : Integrable f₁ := by
    apply (Continuous.continuousOn (by fun_prop :
      Continuous (fun t : ℝ => 1 - t ^ 2))).integrableOn_Icc.mono_set
        Ioc_subset_Icc_self |>.integrable_indicator
    exact measurableSet_Ioc
  have hpoint : ∀ t, testSectionRadius s t ^ 2 = f₀ t + f₁ t := by
    intro t
    exact testSectionRadius_sq_eq_piecewise s t hs0 hs1
  calc
    (∫ t : ℝ, testSectionRadius s t ^ 2) = ∫ t : ℝ, f₀ t + f₁ t := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (∫ t : ℝ, f₀ t) + ∫ t : ℝ, f₁ t := integral_add hf₀ hf₁
    _ = (∫ t in (s - 1)..(s / 2), 1 - (t - s) ^ 2) +
        (∫ t in (s / 2)..1, 1 - t ^ 2) := by
      congr 1
      · change (∫ t : ℝ, (Ioc (s - 1) (s / 2)).indicator
          (fun t => 1 - (t - s) ^ 2) t) = _
        rw [integral_indicator measurableSet_Ioc]
        exact (intervalIntegral.integral_of_le (by linarith [hs1])).symm
      · change (∫ t : ℝ, (Ioc (s / 2) 1).indicator
          (fun t => 1 - t ^ 2) t) = _
        rw [integral_indicator measurableSet_Ioc]
        exact (intervalIntegral.integral_of_le (by linarith [hs1])).symm
end HsVirial
