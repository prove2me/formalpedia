-- Prove2me | Theorems.hex_22.hex_6a.Thm_HsVirial_IsGraphCycle_subset_ground
-- name    : HsVirial.IsGraphCycle.subset_ground
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:35.793022+00:00
-- url     : https://prove2.me/theorems/226a8486-ab88-5f7f-8888-297fa14435ef
-- title:
--   Is Graph Cycle: subset ground
-- statement:
--   The Is Graph Cycle construction uses the subset ground property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L90-L93
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L90-L93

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

theorem HsVirial.IsGraphCycle.subset_ground {G : SimpleGraph V} {C : Finset (Sym2 V)}
    (hC : IsGraphCycle G C) : C ⊆ graphEdgeFinset G := by sorry
