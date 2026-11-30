-- Prove2me | solution 1 for HsVirial.testSectionRadius_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:30:03.058733+00:00
-- url     : https://prove2.me/submissions/cc7d4800-6ade-40e4-b03a-369f1f171d47

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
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
theorem _root_.solution (s t : ℝ) :
    testSectionRadius s t ^ 2 =
      min (max 0 (1 - t ^ 2)) (max 0 (1 - (t - s) ^ 2)) := by
  unfold testSectionRadius
  by_cases h : Real.sqrt (max 0 (1 - t ^ 2)) ≤
      Real.sqrt (max 0 (1 - (t - s) ^ 2))
  · have h' : max 0 (1 - t ^ 2) ≤ max 0 (1 - (t - s) ^ 2) := by
      have hsqrt := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr h
      simpa [Real.sq_sqrt', max_comm] using hsqrt
    rw [min_eq_left h, Real.sq_sqrt', min_eq_left h']
    exact max_eq_left (le_max_left 0 _)
  · have h' : Real.sqrt (max 0 (1 - (t - s) ^ 2)) ≤
        Real.sqrt (max 0 (1 - t ^ 2)) := le_of_not_ge h
    have h'' : max 0 (1 - (t - s) ^ 2) ≤ max 0 (1 - t ^ 2) := by
      have hsqrt := (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mpr h'
      simpa [Real.sq_sqrt', max_comm] using hsqrt
    rw [min_eq_right h', Real.sq_sqrt', min_eq_right h'']
    exact max_eq_left (le_max_left 0 _)
end HsVirial
