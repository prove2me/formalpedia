-- Prove2me | solution 1 for Erdos274.Chamber.dvd_of_meet_of_prime_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:18.049005+00:00
-- url     : https://prove2.me/submissions/1cd3f1fd-23e2-4fde-a421-6caab30cc10c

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
theorem _root_.solution {j k : κ} {δ : G ⧸ F} {p a : ℕ} (hp : p.Prime)
    (ha : a ≠ 0) (hj : loc C F j = p ^ a) (hδj : δ ∈ shadow C F j) (hδk : δ ∈ shadow C F k) :
    p ∣ loc C F k := by
  by_contra h
  have hjk := eq_of_meet_of_coprime C F hδj hδk
    (by rw [hj]; exact Nat.Coprime.pow_left a ((hp.coprime_iff_not_dvd).mpr h))
  subst hjk
  exact h (hj ▸ dvd_pow_self p ha)
end Erdos274.Chamber
