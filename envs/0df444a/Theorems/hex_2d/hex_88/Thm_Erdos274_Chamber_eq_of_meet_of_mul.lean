-- Prove2me | Theorems.hex_2d.hex_88.Thm_Erdos274_Chamber_eq_of_meet_of_mul
-- name    : Erdos274.Chamber.eq_of_meet_of_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:08:14.154931+00:00
-- url     : https://prove2.me/theorems/2d8854a7-27ab-4bd2-8319-f784a3282ba1
-- title:
--   Chamber: eq of meet of mul
-- statement:
--   **Parts whose subgroups multiply out to `F` share no `F`-coset**: their
--   cells in it would meet.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L96-L116
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/Chamber.lean#L96-L116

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

theorem Erdos274.Chamber.eq_of_meet_of_mul {j k : κ} {δ : G ⧸ F} (hδj : δ ∈ shadow C F j)
    (hδk : δ ∈ shadow C F k)
    (hmul : ∀ f ∈ F, ∃ a ∈ C.parts j ⊓ F, ∃ b ∈ C.parts k ⊓ F, f = a * b) : j = k := by sorry
