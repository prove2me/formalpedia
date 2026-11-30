-- Prove2me | solution 1 for HsVirial.testPairDifferencePositionMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:51:56.83667+00:00
-- url     : https://prove2.me/submissions/dfa598a6-9430-44a3-bdee-38c4b2211427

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
import Theorems.hex_a7.hex_91.Thm_HsVirial_hardSpherePairCoordinateEquiv_apply_one
import Theorems.hex_fd.hex_fc.Thm_HsVirial_hardSpherePairCoordinateEquiv_apply_zero
import Theorems.hex_a0.hex_5b.Thm_HsVirial_hardSpherePairCoordinate_block_one
import Theorems.hex_25.hex_06.Thm_HsVirial_hardSpherePairCoordinate_block_zero
import Theorems.hex_7c.hex_68.Thm_HsVirial_hardSphereParentDifferenceLinearMap_apply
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
theorem _root_.solution (p : HS3 × HS3) :
    testPairDifferencePositionMap p = (p.2 - p.1, p.1) := by
  rcases p with ⟨p, q⟩
  apply Prod.ext
  · change (hardSpherePairCoordinateEquiv.symm
      (hardSpherePairDifferenceLinearMap
        (hardSpherePairCoordinateEquiv (p, q)))).2 = q - p
    have houtput := (hardSpherePairCoordinate_block_one
      (hardSpherePairCoordinateEquiv.symm
        (hardSpherePairDifferenceLinearMap
          (hardSpherePairCoordinateEquiv (p, q))))).symm
    rw [show hardSpherePairCoordinateEquiv
        (hardSpherePairCoordinateEquiv.symm
          (hardSpherePairDifferenceLinearMap
            (hardSpherePairCoordinateEquiv (p, q)))) =
        hardSpherePairDifferenceLinearMap
          (hardSpherePairCoordinateEquiv (p, q)) by simp] at houtput
    have hdiff_one :
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
            (fun a => hardSpherePairDifferenceLinearMap
              (hardSpherePairCoordinateEquiv (p, q)) (1, a)) = q - p := by
      unfold hardSpherePairDifferenceLinearMap
      simp only [hardSphereParentDifferenceLinearMap_apply]
      simp [hardSpherePairParent, hardSpherePairCoordinateEquiv_apply_zero,
        hardSpherePairCoordinateEquiv_apply_one]
      apply PiLp.ext
      intro a
      rfl
    exact houtput.trans hdiff_one
  · change (hardSpherePairCoordinateEquiv.symm
      (hardSpherePairDifferenceLinearMap
        (hardSpherePairCoordinateEquiv (p, q)))).1 = p
    have houtput := (hardSpherePairCoordinate_block_zero
      (hardSpherePairCoordinateEquiv.symm
        (hardSpherePairDifferenceLinearMap
          (hardSpherePairCoordinateEquiv (p, q))))).symm
    rw [show hardSpherePairCoordinateEquiv
        (hardSpherePairCoordinateEquiv.symm
          (hardSpherePairDifferenceLinearMap
            (hardSpherePairCoordinateEquiv (p, q)))) =
        hardSpherePairDifferenceLinearMap
          (hardSpherePairCoordinateEquiv (p, q)) by simp] at houtput
    have hdiff_zero :
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
            (fun a => hardSpherePairDifferenceLinearMap
              (hardSpherePairCoordinateEquiv (p, q)) (0, a)) = p := by
      unfold hardSpherePairDifferenceLinearMap
      simp only [hardSphereParentDifferenceLinearMap_apply]
      simp [hardSpherePairParent, hardSpherePairCoordinateEquiv_apply_zero]
    exact houtput.trans hdiff_zero
end HsVirial
