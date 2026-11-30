-- Prove2me | solution 1 for HsVirial.testClosePairDifferenceRegion_real_volume
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:57:04.081879+00:00
-- url     : https://prove2.me/submissions/c877c185-8fba-434e-a70f-fb4b5725c561

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Theorems.hex_5c.hex_44.Thm_HsVirial_testBallIntersection_real_volume_eq_lens_norm
import Theorems.hex_3c.hex_50.Thm_HsVirial_measurableSet_testClosePairDifferenceRegion
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset



set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution :
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      ∫ d : HS3, (ball (0 : HS3) 1).indicator
        (fun d => hardSphereLens ‖d‖) d := by
  have hU : MeasurableSet testClosePairDifferenceRegion :=
    measurableSet_testClosePairDifferenceRegion
  have hsubset : testClosePairDifferenceRegion ⊆
      ball (0 : HS3) 1 ×ˢ ball (0 : HS3) 1 := by
    intro p hp
    exact ⟨hp.1, hp.2.1⟩
  have hball : (volume : Measure HS3) (ball (0 : HS3) 1) < ∞ :=
    measure_ball_lt_top
  have hprod : (volume : Measure (HS3 × HS3))
      (ball (0 : HS3) 1 ×ˢ ball (0 : HS3) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top hball hball
  have hfinite : (volume : Measure (HS3 × HS3))
      testClosePairDifferenceRegion ≠ ∞ :=
    (lt_of_le_of_lt (measure_mono hsubset) hprod).ne
  have hF : Integrable
      (testClosePairDifferenceRegion.indicator (fun _ => (1 : ℝ)))
      (volume : Measure (HS3 × HS3)) := by
    exact (integrableOn_const hfinite).integrable_indicator hU
  calc
    (volume : Measure (HS3 × HS3)).real
        testClosePairDifferenceRegion =
      ∫ p : HS3 × HS3,
        testClosePairDifferenceRegion.indicator (fun _ => (1 : ℝ)) p := by
      symm
      exact integral_indicator_one hU
    _ = ∫ d : HS3, ∫ x : HS3,
        testClosePairDifferenceRegion.indicator (fun _ => (1 : ℝ)) (d, x) := by
      exact integral_prod _ hF
    _ = ∫ d : HS3, (volume : Measure HS3).real
        (Prod.mk d ⁻¹' testClosePairDifferenceRegion) := by
      apply integral_congr_ae
      filter_upwards with d
      exact integral_indicator_one (hU.preimage measurable_prodMk_left)
    _ = ∫ d : HS3, (ball (0 : HS3) 1).indicator
        (fun d => hardSphereLens ‖d‖) d := by
      apply integral_congr_ae
      filter_upwards with d
      by_cases hd : d ∈ ball (0 : HS3) 1
      · have hdnorm : ‖d‖ < 1 := by
          simpa [mem_ball_iff_norm] using hd
        have hsection :
            Prod.mk d ⁻¹' testClosePairDifferenceRegion =
              ball (0 : HS3) 1 ∩ ball (-d) 1 := by
          ext x
          change (d ∈ ball (0 : HS3) 1 ∧
              x ∈ ball (0 : HS3) 1 ∧
              d + x ∈ ball (0 : HS3) 1) ↔
            x ∈ ball (0 : HS3) 1 ∧ x ∈ ball (-d) 1
          constructor
          · rintro ⟨_, hx, hdx⟩
            refine ⟨hx, ?_⟩
            rw [mem_ball_iff_norm] at hdx ⊢
            simpa [sub_zero, add_comm] using hdx
          · rintro ⟨hx, hxd⟩
            refine ⟨hd, hx, ?_⟩
            rw [mem_ball_iff_norm] at hxd ⊢
            simpa [sub_zero, add_comm] using hxd
        have hdnorm' : ‖-d‖ ≤ 1 := by
          rw [norm_neg]
          linarith
        rw [hsection, indicator_of_mem hd,
          testBallIntersection_real_volume_eq_lens_norm (-d) hdnorm']
        simp only [norm_neg]
      · have hsection :
            Prod.mk d ⁻¹' testClosePairDifferenceRegion = (∅ : Set HS3) := by
          ext x
          change (d ∈ ball (0 : HS3) 1 ∧
              x ∈ ball (0 : HS3) 1 ∧
              d + x ∈ ball (0 : HS3) 1) ↔ False
          simp [hd]
        rw [hsection]
        simp [hd]
end HsVirial
