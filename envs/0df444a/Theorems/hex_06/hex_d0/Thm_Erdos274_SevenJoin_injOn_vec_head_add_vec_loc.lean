-- Prove2me | Theorems.hex_06.hex_d0.Thm_Erdos274_SevenJoin_injOn_vec_head_add_vec_loc
-- name    : Erdos274.SevenJoin.injOn_vec_head_add_vec_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:59.323088+00:00
-- url     : https://prove2.me/theorems/06d0f674-2c2b-47b8-bf3d-9137f8a2442d
-- title:
--   Seven Join: inj On vec head add vec loc
-- statement:
--   Parts with distinct indices have distinct vectors `v(hⱼ) + v(ℓⱼ)`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L147-L153
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/CoveringWeights.lean#L147-L153

module
public import Definitions.hex_61.hex_1f.Def_Erdos274_KnownCases_Solvable_DivisorWeight
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
public import Mathlib.Algebra.BigOperators.Field
public import Definitions.hex_f5.hex_8a.Def_Erdos274_KnownCases_Solvable_CoveringWeights
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenJoin
open Set QuotientShadow ExpWeight ApexCharging DivisorWeight
open scoped ENNReal NNReal Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G) [F.Normal]
  {ι : Type*} {q : ι → ℕ}
variable (hq : ∀ i, (q i).Prime) (hqi : Function.Injective q)
include hq hqi

theorem Erdos274.SevenJoin.injOn_vec_head_add_vec_loc [Finite ι] (hsm : Smooth q (Nat.card G)) {J : Set κ}
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) J) :
    Set.InjOn (fun j ↦ vec q (head C F j) + vec q (loc C F j)) J := by sorry
