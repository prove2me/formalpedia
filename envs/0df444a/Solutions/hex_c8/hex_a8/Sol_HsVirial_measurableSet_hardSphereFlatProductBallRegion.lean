-- Prove2me | solution 1 for HsVirial.measurableSet_hardSphereFlatProductBallRegion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:37.096967+00:00
-- url     : https://prove2.me/submissions/87c98a62-f570-4831-9f9f-087ee96cf44e

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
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
theorem _root_.solution (n : Nat) :
    MeasurableSet (hardSphereFlatProductBallRegion n) := by
  rw [show hardSphereFlatProductBallRegion n =
      ⋂ i : Fin n, {x : Fin n × Fin 3 → ℝ |
        (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (fun a => x (i, a)) ∈
          Metric.ball (0 : HSPosition 3) 1} by
    ext x
    simp [hardSphereFlatProductBallRegion]]
  exact MeasurableSet.iInter (fun i => by
    change MeasurableSet ((fun x : Fin n × Fin 3 → ℝ =>
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)) (fun a => x (i, a))) ⁻¹'
        Metric.ball (0 : HSPosition 3) 1)
    apply MeasurableSet.preimage measurableSet_ball
    fun_prop)
end HsVirial
