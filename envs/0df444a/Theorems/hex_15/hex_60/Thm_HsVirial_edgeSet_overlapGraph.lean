-- Prove2me | Theorems.hex_15.hex_60.Thm_HsVirial_edgeSet_overlapGraph
-- name    : HsVirial.edgeSet_overlapGraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:27.102498+00:00
-- url     : https://prove2.me/theorems/15609ad1-d33d-516e-b9bb-1271323d5ee8
-- title:
--   Hs Virial: edge Set overlap Graph
-- statement:
--   The Hs Virial construction uses the edge Set overlap Graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L64-L66
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/MayerNBC.lean#L64-L66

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

theorem HsVirial.edgeSet_overlapGraph (x : Sym2 V → Bool) :
    (overlapGraph x).edgeSet = (activeEdgeFinset x : Set (Sym2 V)) := by sorry
