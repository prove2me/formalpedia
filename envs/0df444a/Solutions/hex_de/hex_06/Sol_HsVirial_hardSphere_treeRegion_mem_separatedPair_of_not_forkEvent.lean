-- Prove2me | solution 1 for HsVirial.hardSphere_treeRegion_mem_separatedPair_of_not_forkEvent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:45:17.016341+00:00
-- url     : https://prove2.me/submissions/adba7995-3da8-4758-bd00-4db13db174b5

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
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
theorem _root_.solution
    {k : Nat} [NeZero k] {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ hardSphereTreeRegion T)
    (hf : hardSphereFork T a b c)
    (havoid : r ∉ hardSphereForkEvent T a b c) :
    hardSphereForkRelativePair r a b c ∈ hardSphereSeparatedPairRegion := by
  have habactive := hr (s(a, b)) hf.2.2.1
  have hacactive := hr (s(a, c)) hf.2.2.2
  rw [hardSphereActiveExact_mk] at habactive hacactive
  have habnorm : ‖hardSpherePosition r b - hardSpherePosition r a‖ < (1 : ℝ) := by
    rw [norm_sub_rev]
    exact of_decide_eq_true habactive
  have hacnorm : ‖hardSpherePosition r c - hardSpherePosition r a‖ < (1 : ℝ) := by
    rw [norm_sub_rev]
    exact of_decide_eq_true hacactive
  have hbcnot : ¬ ‖hardSpherePosition r b - hardSpherePosition r c‖ < (1 : ℝ) := by
    intro hbc
    apply havoid
    exact ⟨hr, hbc⟩
  rw [hardSphereForkRelativePair, hardSphereSeparatedPairRegion]
  simp only [Set.mem_setOf_eq]
  rw [show (hardSpherePosition r b - hardSpherePosition r a) -
      (hardSpherePosition r c - hardSpherePosition r a) =
      hardSpherePosition r b - hardSpherePosition r c by abel]
  refine ⟨?_, ?_, le_of_not_gt hbcnot⟩
  · rw [mem_ball_iff_norm]
    simpa [sub_zero] using habnorm
  · rw [mem_ball_iff_norm]
    simpa [sub_zero] using hacnorm
end HsVirial
