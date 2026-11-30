-- Prove2me | solution 1 for HsVirial.hardSpherePosition_norm_lt_of_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:38:59.757825+00:00
-- url     : https://prove2.me/submissions/192a044e-0e1e-4251-86bc-f3c532c01bff

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
import Theorems.hex_ea.hex_a0.Thm_HsVirial_hardSphereActiveExact_mk
import Theorems.hex_87.hex_ac.Thm_HsVirial_hardSphereEdgeDistance_mk
import Theorems.hex_2c.hex_b0.Thm_HsVirial_norm_sub_le_walk_length
import Theorems.hex_67.hex_3c.Thm_HsVirial_hardSphereEdgeDistance_lt_one_of_overlap
import Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
import Theorems.hex_9f.hex_47.Thm_HsVirial_graphicMatroid_ground
import Theorems.hex_b9.hex_41.Thm_HsVirial_hardSphereActive_mk
import Theorems.hex_a1.hex_9c.Thm_HsVirial_mem_cycleEdgeFinset
import Theorems.hex_b0.hex_86.Thm_HsVirial_mem_graphEdgeFinset
attribute [local simp] HsVirial.coe_graphEdgeFinset
attribute [local simp] HsVirial.graphicMatroid_ground
attribute [local simp] HsVirial.hardSphereActive_mk
attribute [local simp] HsVirial.mem_cycleEdgeFinset
attribute [local simp] HsVirial.mem_graphEdgeFinset


attribute [local simp] HsVirial.hardSpherePosition_zero
attribute [local simp] HsVirial.hardSpherePosition_free
attribute [local simp] HsVirial.hardSphereActiveExact_mk
attribute [local simp] HsVirial.hardSphereEdgeDistance_mk

set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace HsVirial
theorem _root_.solution {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d)
    (hG : (overlapGraph (hardSphereActiveExact r)).Connected)
    (i : Fin k) :
    ‖hardSpherePosition r i‖ < (k : ℝ) := by
  obtain ⟨p, hp⟩ := hG.exists_isPath i 0
  have hedge : ∀ e ∈ p.edges,
      hardSphereEdgeDistance (hardSpherePosition r) e < (1 : ℝ) := by
    intro e he
    exact hardSphereEdgeDistance_lt_one_of_overlap r
      (p.edges_subset_edgeSet he)
  have hpath := norm_sub_le_walk_length p hedge
  have hlen : (p.length : ℝ) < (k : ℝ) := by
    have hlen' : p.length < Fintype.card (Fin k) := hp.length_lt
    have hlen'' : p.length < k := by simpa using hlen'
    exact_mod_cast hlen''
  have hnorm : ‖hardSpherePosition r i‖ ≤ (p.length : ℝ) := by
    simpa only [hardSpherePosition_zero, sub_zero] using hpath
  exact hnorm.trans_lt hlen
end HsVirial
