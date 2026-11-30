-- Prove2me | Theorems.hex_1f.hex_87.Thm_Erdos274_GeometricShadow_mem_upSet
-- name    : Erdos274.GeometricShadow.mem_upSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:40:37.459165+00:00
-- url     : https://prove2.me/theorems/1f87bf25-4563-4596-8cc4-f2099a5f8025
-- title:
--   Geometric Shadow: mem up Set
-- statement:
--   The Geometric Shadow construction uses the mem up Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L26-L29
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/GeometricShadow/UpSet.lean#L26-L29

module
public import Definitions.hex_58.hex_53.Def_Erdos274_Arithmetic_DivisorMass
public import Mathlib.NumberTheory.Divisors
public import Definitions.hex_3d.hex_8c.Def_Erdos274_KnownCases_Solvable_GeometricShadow_UpSet
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.GeometricShadow
open Finset

theorem Erdos274.GeometricShadow.mem_upSet {r d : ℕ} {S : Finset ℕ} :
    d ∈ upSet r S ↔ d ∈ r.divisors ∧ ∃ s ∈ S, d ∣ s := by sorry
