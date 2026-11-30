-- Prove2me | solution 1 for HsVirial.continuous_hardSpherePosition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:26:04.528137+00:00
-- url     : https://prove2.me/submissions/311b42dc-4043-4004-b29e-2a59520b50cf

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
import Theorems.hex_7b.hex_ae.Thm_HsVirial_hardSpherePosition_zero
import Theorems.hex_a3.hex_dd.Thm_HsVirial_hardSpherePosition_free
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
    (i : Fin k) :
    Continuous (hardSpherePosition (k := k) (d := d) · i) := by
  by_cases hi : i = 0
  · subst i
    simpa using
      (continuous_const : Continuous
        (fun _ : HardSphereConfiguration k d => (0 : HSPosition d)))
  · let j : Fin (k - 1) := hardSphereFreeIndex i hi
    rw [show (hardSpherePosition (k := k) (d := d) · i) =
      (fun r => r j) by
        funext r
        simp [hardSpherePosition, j, hi]]
    exact continuous_apply j
end HsVirial
