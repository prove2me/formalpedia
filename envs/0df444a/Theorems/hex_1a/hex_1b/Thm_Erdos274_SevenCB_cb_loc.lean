-- Prove2me | Theorems.hex_1a.hex_1b.Thm_Erdos274_SevenCB_cb_loc
-- name    : Erdos274.SevenCB.cb_loc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:09:12.503049+00:00
-- url     : https://prove2.me/theorems/1a1b5cef-94e3-4bc5-8293-bad4b4f7270f
-- title:
--   Seven CB: cb loc
-- statement:
--   **(CB) for the parts of a covering.**
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenCB.lean#L45-L50
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/SevenCB.lean#L45-L50

module
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Definitions.hex_d1.hex_bc.Def_Erdos274_KnownCases_Solvable_SevenCB
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.SevenCB
open QuotientShadow SevenJoin Chamber CyclotomicBlock ExactEight
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)
omit [Fintype G]

theorem Erdos274.SevenCB.cb_loc [Finite G] [Group.IsSolvable G] {p : ℕ} [Fact p.Prime]
    (hres : IsPResidual p F) {j : κ} (hj : ¬ F ≤ C.parts j) (hpj : ¬ p ∣ loc C F j) :
    ∃ q, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G ∧ q ^ orderOf (q : ZMod p) ∣ loc C F j := by sorry
