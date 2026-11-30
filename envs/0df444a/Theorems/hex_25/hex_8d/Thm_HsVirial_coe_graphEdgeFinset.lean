-- Prove2me | Theorems.hex_25.hex_8d.Thm_HsVirial_coe_graphEdgeFinset
-- name    : HsVirial.coe_graphEdgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:32.080345+00:00
-- url     : https://prove2.me/theorems/258d7095-d988-5aa1-953d-c11ab36b0b8f
-- title:
--   Hs Virial: coe graph Edge Finset
-- statement:
--   The Hs Virial construction uses the coe graph Edge Finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L40-L43
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L40-L43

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
omit [DecidableEq V]

theorem HsVirial.coe_graphEdgeFinset (G : SimpleGraph V) :
    (graphEdgeFinset G : Set (Sym2 V)) = G.edgeSet := by sorry
