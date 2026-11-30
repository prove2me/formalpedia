-- Prove2me | Theorems.hex_3e.hex_09.Thm_Lax689794Proofs_Chars_applyPlan_spec
-- name    : Lax689794Proofs.Chars.applyPlan_spec
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:16:41.017452+00:00
-- url     : https://prove2.me/theorems/3e0984a2-e27f-5531-8dc9-8abb7fdcfbeb
-- title:
--   An introduce plan realizes a partial tree decomposition
-- statement:
--   For a valid introduce node and a width-bounded partial decomposition of its child, a candidate plan whose normalized characteristic satisfies the width bound constructs a valid partial decomposition at the introduce node. Its characteristic satisfies the domination relation with the normalized candidate.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Chars/Extract.lean#L1116

import Definitions.hex_73.hex_3c.Def_BodlaenderKloks_CharacteristicTables
import Definitions.hex_a6.hex_e1.Def_EdgeSublinearMWIS_Main_NativeSchemeInterfaces
import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_50.hex_d6.Def_Lax228581_Treewidth
import Definitions.hex_a4.hex_34.Def_Lax689794_GraphWords
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
set_option linter.unusedVariables false
open Lax689794Proofs Lax689794Proofs.Chars
open Lax689794Proofs.Seq Lax689794Proofs.Trees CT

theorem Lax689794Proofs.Chars.applyPlan_spec {adj : Adj} {v : ℕ} {c : NT} {k : ℕ} {t : RT} (hg : (NT.intro v c).Good adj)
    (hs : ∀ u ∈ c.under, adj u v = true → adj v u = true)
    (h : PTD adj c k t) {path : List ℕ} {p : Plan} {r : CT}
    (hr : (path, p, r) ∈ CT.introPlans v (nbrs adj v c.bag) (t.char c.bag))
    (hk : (CT.norm r).maxEntry ≤ k + 1) :
    PTD adj (.intro v c) k (applyPlan v (nbrs adj v c.bag) c.bag path p t) ∧
      DomC ((applyPlan v (nbrs adj v c.bag) c.bag path p t).char (insert v c.bag)) (CT.norm r) := by sorry
