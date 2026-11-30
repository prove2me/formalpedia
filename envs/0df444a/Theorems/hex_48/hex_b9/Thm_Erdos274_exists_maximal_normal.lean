-- Prove2me | Theorems.hex_48.hex_b9.Thm_Erdos274_exists_maximal_normal
-- name    : Erdos274.exists_maximal_normal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:44.795154+00:00
-- url     : https://prove2.me/theorems/48b90a28-1e87-5828-b3e5-eec811d81bbb
-- title:
--   Erdos274: exists maximal normal
-- statement:
--   A nontrivial finite group has a maximal proper normal subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MaximalNormal.lean#L29-L40
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/FiniteGroup/MaximalNormal.lean#L29-L40

module
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.Data.Fintype.Powerset
public import Definitions.hex_da.hex_a8.Def_Erdos274_FiniteGroup_MaximalNormal
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
universe u

theorem Erdos274.exists_maximal_normal (G : Type u) [Group G] [Finite G] [Nontrivial G] :
    ∃ L : Subgroup G, L.Normal ∧ L ≠ ⊤ ∧
      ∀ N : Subgroup G, N.Normal → N ≠ ⊤ → L ≤ N → N = L := by sorry
