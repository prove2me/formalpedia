-- Prove2me | Theorems.hex_39.hex_1c.Thm_HsVirial_connectedEdgeSubsets_overlap
-- name    : HsVirial.connectedEdgeSubsets_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:35.218959+00:00
-- url     : https://prove2.me/theorems/391c4944-f1e1-5db9-98f0-cb53706d2f01
-- title:
--   Hs Virial: connected Edge Subsets overlap
-- statement:
--   The Hs Virial construction uses the connected Edge Subsets overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L126-L137
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L126-L137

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
omit [LinearOrder (Sym2 V)]

theorem HsVirial.connectedEdgeSubsets_overlap (x : Sym2 V → Bool) :
    connectedEdgeSubsets (overlapGraph x) =
      (completeConnectedEdgeSubsets).filter (fun A => A ⊆ activeEdgeFinset x) := by sorry
