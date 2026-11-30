-- Prove2me | Theorems.hex_0c.hex_b8.Thm_HsVirial_graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected
-- name    : HsVirial.graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:01.826124+00:00
-- url     : https://prove2.me/theorems/0cb8042c-e0c7-54b6-a43d-7ee6aad3c413
-- title:
--   Hs Virial: graph NBCTree Subsets eq graph NBCBase Subsets of connected
-- statement:
--   The Hs Virial construction uses the graph NBCTree Subsets eq graph NBCBase Subsets of connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L319-L334
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L319-L334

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

theorem HsVirial.graphNBCTreeSubsets_eq_graphNBCBaseSubsets_of_connected
    {G : SimpleGraph V} (hG : G.Connected) :
    graphNBCTreeSubsets G = graphNBCBaseSubsets G := by sorry
