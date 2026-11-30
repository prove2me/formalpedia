-- Prove2me | solution 1 for HsVirial.hardSphereFlatProductBallRegion_subset_closedBall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:43:01.623135+00:00
-- url     : https://prove2.me/submissions/eb0b0c74-1868-4be2-bf61-32d3e9a2d5f9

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
    hardSphereFlatProductBallRegion n ⊆
      closedBall (0 : Fin n × Fin 3 → ℝ) 1 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1)).2
  intro q
  have hblock : (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => x (q.1, a)) ∈ Metric.ball (0 : HSPosition 3) 1 := hx q.1
  have hnorm : ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => x (q.1, a))‖ < (1 : ℝ) := by
    simpa [mem_ball_iff_norm] using hblock
  have hcoord : ‖x q‖ ≤ ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
      (fun a => x (q.1, a))‖ := by
    change ‖(fun a => x (q.1, a)) q.2‖ ≤
      ‖(MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => x (q.1, a))‖
    exact PiLp.norm_apply_le
      ((MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
        (fun a => x (q.1, a))) q.2
  exact hcoord.trans hnorm.le
end HsVirial
