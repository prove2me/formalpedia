-- Prove2me | solution 1 for PeterfalviProblem.Paley.addClosure_paleySet_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:18.6951+00:00
-- url     : https://prove2.me/submissions/7c710353-fd45-4f03-8694-ed1d8028b385

import Mathlib.FieldTheory.Finite.Basic
import Definitions.hex_18.hex_e5.Def_PeterfalviProblem_Algebra_PaleySet
import Theorems.hex_0c.hex_f7.Thm_PeterfalviProblem_Paley_not_isSquare_neg_one
import Theorems.hex_7c.hex_74.Thm_PeterfalviProblem_Paley_card_paleySet_lower

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.Paley
open Finset
variable {F : Type*} [Field F]
namespace PeterfalviProblem.Paley
theorem _root_.solution [Fintype F] (h3 : ringChar F = 3)
    (h4 : Fintype.card F % 4 = 3) (h9 : 9 < Fintype.card F) :
    AddSubgroup.closure (paleySet F) = ⊤ := by
  classical
  have : CharP F 3 := ringChar.of_eq h3
  have h30 : (3 : F) = 0 := by
    have := CharP.cast_eq_zero F 3
    exact_mod_cast this
  have hchar2 : ringChar F ≠ 2 := by rw [h3]; norm_num
  have hnegsq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one hchar2 h4
  set A : AddSubgroup F := AddSubgroup.closure (paleySet F) with hA
  set T : Finset F := {a ∈ univ | a ∈ paleySet F} with hT
  have hTmem : ∀ a, a ∈ T ↔ a ∈ paleySet F := by intro a; simp [hT]
  -- `T` and `-T` are disjoint, and both lie in `A`
  have hdisj : Disjoint T (T.image (fun a => -a)) := by
    refine Finset.disjoint_left.mpr ?_
    intro a haT haneg
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp haneg
    obtain ⟨ha0, hasq, -, -⟩ := (hTmem a).mp haT
    obtain ⟨-, hbsq, -, -⟩ := (hTmem b).mp hb
    have hb' : b = -a := by linear_combination -hba
    refine hnegsq ?_
    have hneg : (-1 : F) = b * a⁻¹ := by rw [hb', neg_mul, mul_inv_cancel₀ ha0]
    rw [hneg]
    exact hbsq.mul hasq.inv
  have hsub : T ∪ T.image (fun a => -a) ⊆ (A : Set F).toFinset := by
    intro a ha
    rw [Set.mem_toFinset]
    rcases Finset.mem_union.mp ha with h | h
    · exact AddSubgroup.subset_closure ((hTmem a).mp h)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact neg_mem (AddSubgroup.subset_closure ((hTmem b).mp hb))
  have hcardA : 2 * #T ≤ Nat.card A := by
    have hcard : #(T ∪ T.image (fun a => -a)) = 2 * #T := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ neg_injective]
      ring
    have hle := Finset.card_le_card hsub
    rw [hcard, Set.toFinset_card, ← Nat.card_eq_fintype_card] at hle
    exact hle
  -- a proper additive subgroup of a field of characteristic three has index at least three
  by_contra hne
  have hmul : Nat.card A * A.index = Nat.card F := AddSubgroup.card_mul_index A
  have hindex : 3 ≤ A.index := by
    have hne1 : A.index ≠ 1 := fun h => hne (AddSubgroup.index_eq_one.mp h)
    obtain ⟨n, -, hn⟩ := FiniteField.card F 3
    have hdvd : A.index ∣ 3 ^ (n : ℕ) :=
      ⟨Nat.card A, by rw [← hn, ← Nat.card_eq_fintype_card, ← hmul]; ring⟩
    obtain ⟨r, hr, hrdvd⟩ := Nat.exists_prime_and_dvd hne1
    have hr3 : r = 3 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp
      (Nat.Prime.dvd_of_dvd_pow hr (hrdvd.trans hdvd))
    have hpos : 0 < A.index := Nat.pos_of_ne_zero fun h0 => by
      have hcardF : 0 < Nat.card F := Nat.card_pos
      rw [h0, mul_zero] at hmul
      omega
    exact hr3 ▸ Nat.le_of_dvd hpos hrdvd
  have h3A : 3 * Nat.card A ≤ Fintype.card F := by
    calc 3 * Nat.card A ≤ A.index * Nat.card A := Nat.mul_le_mul_right _ hindex
      _ = Nat.card F := by rw [mul_comm]; exact hmul
      _ = Fintype.card F := Nat.card_eq_fintype_card
  have hlower : Fintype.card F - 3 ≤ 4 * #T := card_paleySet_lower h30 hnegsq T hTmem
  omega
end PeterfalviProblem.Paley
