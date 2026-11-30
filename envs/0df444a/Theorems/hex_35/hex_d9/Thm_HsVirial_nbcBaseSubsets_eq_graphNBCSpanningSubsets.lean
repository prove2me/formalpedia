-- Prove2me | Theorems.hex_35.hex_d9.Thm_HsVirial_nbcBaseSubsets_eq_graphNBCSpanningSubsets
-- name    : HsVirial.nbcBaseSubsets_eq_graphNBCSpanningSubsets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:12.201135+00:00
-- url     : https://prove2.me/theorems/35d9aa07-ce7d-5d8a-8d33-ce4c4cc2f42e
-- title:
--   Hs Virial: nbc Base Subsets eq graph NBCSpanning Subsets
-- statement:
--   The Hs Virial construction uses the nbc Base Subsets eq graph NBCSpanning Subsets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L332-L348
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L332-L348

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

theorem HsVirial.nbcBaseSubsets_eq_graphNBCSpanningSubsets
    {G : SimpleGraph V} {M : Matroid (Sym2 V)}
    (hground : M.E = G.edgeSet)
    (hspanning : ∀ (A : Finset (Sym2 V)),
      A ⊆ graphEdgeFinset G →
        (M.Spanning (A : Set (Sym2 V)) ↔ IsGraphSpanning G A))
    (hcircuits : ∀ C : Finset (Sym2 V),
      M.IsCircuit (C : Set (Sym2 V)) ↔ IsGraphCycle G C) :
    nbcBaseSubsets M = graphNBCSpanningSubsets G := by sorry
