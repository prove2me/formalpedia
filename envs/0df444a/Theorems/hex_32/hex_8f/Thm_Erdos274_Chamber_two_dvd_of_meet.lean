-- Prove2me | Theorems.hex_32.hex_8f.Thm_Erdos274_Chamber_two_dvd_of_meet
-- name    : Erdos274.Chamber.two_dvd_of_meet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:12:19.234441+00:00
-- url     : https://prove2.me/theorems/328f101d-10ae-4f91-afeb-cbbd0f0ab17c
-- title:
--   Chamber: two dvd of meet
-- statement:
--   The parity consequence for a part meeting an exact-8 part.  The stronger
--   exact-eight conclusion is proved in `ExactEight`.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L180-L182
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L180-L182

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Chamber
open QuotientShadow SevenJoin
open scoped Pointwise
universe u v
variable {G : Type u} [Group G] [Fintype G] {κ : Type v} [Fintype κ]
  (C : Group.ExactCovering G κ) (F : Subgroup G)

theorem Erdos274.Chamber.two_dvd_of_meet {j k : κ} {δ : G ⧸ F} (hj : loc C F j = 2 ^ orderOf (2 : ZMod 7))
    (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) : 2 ∣ loc C F k := by sorry
