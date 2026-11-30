-- Prove2me | Theorems.hex_1b.hex_a8.Thm_HsVirial_isGraphForest_of_card_le_two
-- name    : HsVirial.isGraphForest_of_card_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:11.216199+00:00
-- url     : https://prove2.me/theorems/1ba84c4a-e856-5ff1-b382-a00d94f2130c
-- title:
--   Hs Virial: is Graph Forest of card le two
-- statement:
--   The Hs Virial construction uses the is Graph Forest of card le two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L42-L63
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereFork.lean#L42-L63

import Definitions.hex_b1.hex_fd.Def_HardSphereMeasure
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_4c.hex_4d.Def_HardSphereFork
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.isGraphForest_of_card_le_two
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {A : Finset (Sym2 V)}
    (hA : A ⊆ graphEdgeFinset G) (hcard : A.card ≤ 2) :
    IsGraphForest G A := by sorry
