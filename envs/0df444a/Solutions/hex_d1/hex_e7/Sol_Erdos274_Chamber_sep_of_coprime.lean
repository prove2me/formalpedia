-- Prove2me | solution 1 for Erdos274.Chamber.sep_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:21.347821+00:00
-- url     : https://prove2.me/submissions/936a490e-b8d7-47f4-b793-7759a7a12fd1

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_0d.hex_25.Thm_Erdos274_Chamber_eq_of_meet_of_coprime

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
namespace Erdos274.Chamber
theorem _root_.solution {j k : κ} (hj : loc C F j = 7)
    (hk : loc C F k = 2 ^ orderOf (2 : ZMod 7)) :
    Disjoint (shadow C F j) (shadow C F k) := by
  rw [Set.disjoint_left]
  intro δ hδj hδk
  have hcop : Nat.Coprime 7 (2 ^ orderOf (2 : ZMod 7)) :=
    Nat.Coprime.pow_right _ (by norm_num)
  have hjk := eq_of_meet_of_coprime C F hδj hδk (by rw [hj, hk]; exact hcop)
  subst hjk
  rw [hj] at hk
  rw [← hk] at hcop
  norm_num at hcop
end Erdos274.Chamber
