-- Prove2me | Theorems.hex_24.hex_d9.Thm_HsVirial_graphSpanning_iff_connected_of_connected
-- name    : HsVirial.graphSpanning_iff_connected_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:07.877147+00:00
-- url     : https://prove2.me/theorems/24d92faf-24c7-570c-8f0c-8aa84270a794
-- title:
--   Hs Virial: graph Spanning iff connected of connected
-- statement:
--   The Hs Virial construction uses the graph Spanning iff connected of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L296-L317
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L296-L317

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
omit [DecidableEq V] [LinearOrder (Sym2 V)]

theorem HsVirial.graphSpanning_iff_connected_of_connected
    {G : SimpleGraph V} (hG : G.Connected) {A : Finset (Sym2 V)}
    (_hA : A ⊆ graphEdgeFinset G) :
    IsGraphSpanning G A ↔
      (SimpleGraph.fromEdgeSet (A : Set (Sym2 V))).Connected := by sorry
