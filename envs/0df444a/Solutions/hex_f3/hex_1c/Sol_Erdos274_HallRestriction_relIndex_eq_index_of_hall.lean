-- Prove2me | solution 1 for Erdos274.HallRestriction.relIndex_eq_index_of_hall
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:29:04.348366+00:00
-- url     : https://prove2.me/submissions/9fb5cb3f-eed3-47f5-ac18-0d22ffb7cd08

module
public import Definitions.hex_bf.hex_de.Def_Erdos274_ExactCovering_Counting_Volume
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Definitions.hex_26.hex_4f.Def_Erdos274_KnownCases_Solvable_HallRestriction
public import Theorems.hex_43.hex_13.Thm_Erdos274_Group_ExactCovering_cellEquiv_apply
public import Theorems.hex_d4.hex_d5.Thm_Erdos274_divisorClosure_empty
public import Theorems.hex_62.hex_ef.Thm_Erdos274_divisorClosure_singleton
public import Theorems.hex_a6.hex_9a.Thm_Erdos274_divisorMass_empty
public import Theorems.hex_af.hex_f9.Thm_Erdos274_divisorMass_singleton
public import Theorems.hex_d8.hex_d0.Thm_Erdos274_mass_empty
attribute [local simp] Erdos274.Group.ExactCovering.cellEquiv_apply
attribute [local simp] Erdos274.divisorClosure_empty
attribute [local simp] Erdos274.divisorClosure_singleton
attribute [local simp] Erdos274.divisorMass_empty
attribute [local simp] Erdos274.divisorMass_singleton
attribute [local simp] Erdos274.mass_empty



set_option autoImplicit true
@[expose] public section
public section
universe u v
open Erdos274
open Erdos274.HallRestriction
open MulAction Finset
open scoped Pointwise
variable {G : Type u} [Group G]
namespace Erdos274.HallRestriction
theorem _root_.solution [Finite G] {K X : Subgroup G}
    (hcop : Nat.Coprime (Nat.card K) K.index) (hdvd : K.index ∣ Nat.card X) :
    X.relIndex K = X.index := by
  have hk0 : Nat.card K ≠ 0 := Nat.card_pos.ne'
  have hm0 : K.index ≠ 0 := K.index_ne_zero_of_finite
  have ha0 : 0 < Nat.card (X.subgroupOf K) := Nat.card_pos
  -- `a = |K ⊓ X|` divides both `|K|` and `|X|`
  have hak : Nat.card (X.subgroupOf K) ∣ Nat.card K :=
    Subgroup.card_subgroup_dvd_card (X.subgroupOf K)
  have hcard : Nat.card (X.subgroupOf K) = Nat.card (X ⊓ K : Subgroup G) := by
    rw [← Subgroup.inf_subgroupOf_right]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right)).toEquiv
  have hax : Nat.card (X.subgroupOf K) ∣ Nat.card X := by
    rw [hcard]
    exact Subgroup.card_dvd_of_le inf_le_left
  -- the two Lagrange identities
  have hrel : X.relIndex K * Nat.card (X.subgroupOf K) = Nat.card K :=
    Subgroup.index_mul_card (X.subgroupOf K)
  have hgk : K.index * Nat.card K = Nat.card G := Subgroup.index_mul_card K
  have hgx : X.index * Nat.card X = Nat.card G := Subgroup.index_mul_card X
  -- split off the `p`-part of `|X|`
  obtain ⟨x', hx'⟩ := hdvd
  have hx'k : X.index * x' = Nat.card K := by
    have h1 : K.index * (X.index * x') = K.index * Nat.card K := by
      rw [hgk, ← hgx, hx']; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0) h1
  have hx'0 : x' ≠ 0 := by
    rintro rfl
    simp only [Nat.mul_zero] at hx'k
    exact hk0 hx'k.symm
  -- `a ∣ x'`, since `a` is coprime to the index of `K`
  have hax' : Nat.card (X.subgroupOf K) ∣ x' := by
    have hcop_am : Nat.Coprime (Nat.card (X.subgroupOf K)) K.index :=
      Nat.Coprime.coprime_dvd_left hak hcop
    have h2 : Nat.card (X.subgroupOf K) ∣ K.index * x' := by
      rw [← hx']
      exact hax
    exact hcop_am.dvd_of_dvd_mul_left h2
  have hale : Nat.card (X.subgroupOf K) ≤ x' := Nat.le_of_dvd (Nat.pos_of_ne_zero hx'0) hax'
  -- the injection `K ⧸ (K ⊓ X) ↪ G ⧸ X`
  have hle : X.relIndex K ≤ X.index := by
    have hne : X.relIndex ⊤ ≠ 0 := by
      rw [Subgroup.relIndex_top_right]
      exact X.index_ne_zero_of_finite
    have h := Subgroup.relIndex_le_of_le_right (le_top : K ≤ ⊤) hne
    rwa [Subgroup.relIndex_top_right] at h
  refine Nat.eq_of_mul_eq_mul_right ha0 (Nat.le_antisymm ?_ ?_)
  · exact Nat.mul_le_mul_right _ hle
  · calc X.index * Nat.card (X.subgroupOf K)
        ≤ X.index * x' := Nat.mul_le_mul_left _ hale
      _ = Nat.card K := hx'k
      _ = X.relIndex K * Nat.card (X.subgroupOf K) := hrel.symm
end Erdos274.HallRestriction
