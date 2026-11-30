-- Prove2me | Theorems.hex_2a.hex_71.Thm_HsVirial_graphEdgeLT_iff
-- name    : HsVirial.graphEdgeLT_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:50.693348+00:00
-- url     : https://prove2.me/theorems/2a7132bd-9e2c-5943-9e93-42d864e6f6b6
-- title:
--   Hs Virial: graph Edge LT iff
-- statement:
--   The Hs Virial construction uses the graph Edge LT iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L111-L114
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L111-L114

import Definitions.hex_e0.hex_b0.Def_NBCMatroid
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_31.hex_4c.Def_NBCGraph
set_option autoImplicit true
open HsVirial
open Set
open SimpleGraph
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]
variable [LinearOrder (Sym2 V)]
omit [Fintype V] [DecidableEq V]

theorem HsVirial.graphEdgeLT_iff {a b : Sym2 V} :
    graphEdgeLT a b ↔ graphEdgeLE a b ∧ ¬graphEdgeLE b a := by sorry
