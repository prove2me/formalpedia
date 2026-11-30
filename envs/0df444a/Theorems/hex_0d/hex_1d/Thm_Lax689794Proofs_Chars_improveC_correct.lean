-- Prove2me | Theorems.hex_0d.hex_1d.Thm_Lax689794Proofs_Chars_improveC_correct
-- name    : Lax689794Proofs.Chars.improveC_correct
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T15:14:37.755685+00:00
-- url     : https://prove2.me/theorems/0d1daa60-6150-5924-aeb5-5307b3926a7c
-- title:
--   Correctness and output size of tree-decomposition improvement
-- statement:
--   Given a nice decomposition on a vertex set and symmetric adjacency on the ambient set, the characteristic-table improvement algorithm fails exactly when the induced graph has no decomposition of the requested width. Every successful output is nice, has the requested width bound and has at most $(|U|+2)^2$ nodes on vertex set $U$.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Wrap/ImproveC.lean#L50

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
open Lax689794Proofs Lax689794Proofs.Chars
open Lax689794Proofs.Trees Lax689794Proofs.Trees.NT

theorem Lax689794Proofs.Chars.improveC_correct {adj : Adj} {W : Finset ℕ} (hs : adj.SymmOn W) {U : Finset ℕ} (hU : U ⊆ W) {nt : NT}
    {l : ℕ} (hnt : nt.IsNiceTD adj.graph U l) (k : ℕ) :
    (improveC adj k nt = none ↔ ¬ HasTW adj U k) ∧
    (∀ t', improveC adj k nt = some t' →
      t'.IsNiceTD adj.graph U k ∧ t'.size ≤ (U.card + 2) * (U.card + 2)) := by sorry
