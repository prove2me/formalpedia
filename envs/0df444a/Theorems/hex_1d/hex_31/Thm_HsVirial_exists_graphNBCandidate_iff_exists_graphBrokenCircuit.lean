-- Prove2me | Theorems.hex_1d.hex_31.Thm_HsVirial_exists_graphNBCandidate_iff_exists_graphBrokenCircuit
-- name    : HsVirial.exists_graphNBCandidate_iff_exists_graphBrokenCircuit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:19:17.860389+00:00
-- url     : https://prove2.me/theorems/1d3133da-4a25-58ab-a8ff-0f76a2119613
-- title:
--   Hs Virial: exists graph NBCandidate iff exists graph Broken Circuit
-- statement:
--   The Hs Virial construction uses the exists graph NBCandidate iff exists graph Broken Circuit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L162-L171
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCGraph.lean#L162-L171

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
omit [Fintype V]

theorem HsVirial.exists_graphNBCandidate_iff_exists_graphBrokenCircuit
    {G : SimpleGraph V} {A : Finset (Sym2 V)} :
    (∃ e, IsGraphNBCandidate G A e) ↔
      ∃ B, IsGraphBrokenCircuit G B ∧
        (B : Set (Sym2 V)) ⊆ (A : Set (Sym2 V)) := by sorry
