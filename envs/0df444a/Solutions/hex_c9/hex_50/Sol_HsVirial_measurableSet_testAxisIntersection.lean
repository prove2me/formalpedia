-- Prove2me | solution 1 for HsVirial.measurableSet_testAxisIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:34:25.276937+00:00
-- url     : https://prove2.me/submissions/c76cc639-e686-4af9-aa43-afe9dad0534d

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
theorem _root_.solution (s : ℝ) :
    MeasurableSet (testAxisIntersection s) := by
  rw [show testAxisIntersection s =
      {p : ℝ × HS2 | p.1 ^ 2 + ‖p.2‖ ^ 2 < (1 : ℝ)} ∩
        {p : ℝ × HS2 | (p.1 - s) ^ 2 + ‖p.2‖ ^ 2 < (1 : ℝ)} by
    ext p
    simp [testAxisIntersection]]
  have h0 : Measurable (fun p : ℝ × HS2 => p.1 ^ 2 + ‖p.2‖ ^ 2) := by
    fun_prop
  have h1 : Measurable
      (fun p : ℝ × HS2 => (p.1 - s) ^ 2 + ‖p.2‖ ^ 2) := by
    fun_prop
  exact (MeasurableSet.preimage measurableSet_Iio h0).inter
    (MeasurableSet.preimage measurableSet_Iio h1)
end HsVirial
