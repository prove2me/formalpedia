-- Prove2me | Theorems.hex_0a.hex_98.Thm_Lax689794Proofs_Seq_nf_length_le
-- name    : Lax689794Proofs.Seq.nf_length_le
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-28T16:11:21.902828+00:00
-- url     : https://prove2.me/theorems/0a988a2b-0a00-5aab-9028-35e6421abf78
-- title:
--   Length of a typical-sequence normal form
-- statement:
--   Let $a$ be a sequence of natural numbers in normal form for the typical-sequence reductions. If every entry is at most $L$, then $$|a|\le 2L+1.$$ This bounds the length of a sequence stored at a tree-decomposition boundary.
-- source:
--   https://github.com/yuvalyitz/treewidth-lax/blob/b6743cf02087f552d8f023581f4718e68c42e444/proofs/Lax689794Proofs/Seq/Structure.lean#L487

import Definitions.hex_a5.hex_fb.Def_BodlaenderKloks_CharacteristicOperations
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
open Lax689794Proofs Lax689794Proofs.Seq

theorem Lax689794Proofs.Seq.nf_length_le {n : List ℕ} {L : ℕ} (h : NF n) (hL : ∀ x ∈ n, x ≤ L) :
    n.length ≤ 2 * L + 1 := by sorry
