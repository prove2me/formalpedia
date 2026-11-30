-- Prove2me | solution 1 for HsVirial.graphNBC_zero_of_not_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:26.414141+00:00
-- url     : https://prove2.me/submissions/fdfde45e-f881-413f-a2e5-4dbc78d9ee10

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.Normed.Ring.Int
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Definitions.hex_e8.hex_d4.Def_MayerNBC

set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder (Sym2 V)]
namespace HsVirial
theorem _root_.solution {G : SimpleGraph V}
    (hG : ¬G.Connected) : NBC G = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro A hA
  have hA' := Finset.mem_filter.mp hA
  have hle : SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) ≤ G := by
    apply (SimpleGraph.fromEdgeSet_le G).mpr
    intro e he
    exact (hA'.2).1.1 he.1
  exact hG ((hA'.2).2.1.mono hle)
end HsVirial
