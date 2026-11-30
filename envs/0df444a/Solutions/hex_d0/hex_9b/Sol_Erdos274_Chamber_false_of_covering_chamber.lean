-- Prove2me | solution 1 for Erdos274.Chamber.false_of_covering_chamber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:09:10.753019+00:00
-- url     : https://prove2.me/submissions/f5ef7ac8-bb05-450b-b3c4-649968c36004

module
public import Definitions.hex_36.hex_4d.Def_Erdos274_KnownCases_Solvable_SevenJoin
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Theorems.hex_d1.hex_e7.Thm_Erdos274_Chamber_sep_of_coprime
public import Theorems.hex_a0.hex_56.Thm_Erdos274_Chamber_seven_dvd_of_meet
public import Theorems.hex_32.hex_8f.Thm_Erdos274_Chamber_two_dvd_of_meet
public import Theorems.hex_7e.hex_c8.Thm_Erdos274_SevenJoin_false_of_covering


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
theorem _root_.solution [Group.IsSolvable G] [F.Normal]
    (hG : ∀ p, p.Prime → p ∣ Nat.card G → p ≤ 7)
    (hdist : Set.InjOn (fun j ↦ (C.parts j).index) (nonUniv C F))
    (hne : (nonUniv C F).Nonempty)
    (hCB : ∀ j ∈ nonUniv C F, 7 ∣ loc C F j ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F j ∨
      3 ^ orderOf (3 : ZMod 7) ∣ loc C F j ∨ 5 ^ orderOf (5 : ZMod 7) ∣ loc C F j)
    (h8 : ∀ j k, loc C F j = 2 ^ orderOf (2 : ZMod 7) →
      ∀ δ ∈ shadow C F j, δ ∈ shadow C F k → 2 ∣ loc C F k →
        7 ∣ loc C F k ∨ 2 ^ orderOf (2 : ZMod 7) ∣ loc C F k) : False := by
  refine false_of_covering C F hG hdist hne hCB ?_ fun j k hj hk ↦ sep_of_coprime C F hj hk
  rintro j k (hj | hj) δ hδj hδk
  · exact Or.inl (seven_dvd_of_meet C F hj hδj hδk)
  · exact h8 j k hj δ hδj hδk (two_dvd_of_meet C F hj hδj hδk)
end Erdos274.Chamber
