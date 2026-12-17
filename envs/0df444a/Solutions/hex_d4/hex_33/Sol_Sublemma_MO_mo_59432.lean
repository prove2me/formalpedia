-- Prove2me | solution 1 for Sublemma.MO.mo_59432
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:31:29.900887+00:00
-- url     : https://prove2.me/submissions/58a27751-e8c2-41dd-a934-8dc7d2db5232

import Mathlib

set_option autoImplicit false

open Pointwise

open Pointwise

namespace MO59432Aux

theorem lower (A : Finset ℤ) : A.Nonempty → 2 * A.card ≤ (A + A).card + 1 := by
  induction A using Finset.induction_on_max with
  | empty => intro h; exact absurd h (by simp)
  | insert m B hB ih =>
    intro _
    have hm : m ∉ B := fun h => lt_irrefl _ (hB m h)
    rw [Finset.card_insert_of_notMem hm]
    rcases B.eq_empty_or_nonempty with rfl | hne
    · simp
    · have ih' := ih hne
      set M := B.max' hne with hM
      have hMB : M ∈ B := Finset.max'_mem B hne
      have hsub : (B + B) ∪ {m + M, m + m} ⊆ (insert m B + insert m B) := by
        intro x hx
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | rfl | rfl
        · exact Finset.add_subset_add (Finset.subset_insert _ _) (Finset.subset_insert _ _) hx
        · exact Finset.add_mem_add (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hMB)
        · exact Finset.add_mem_add (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
      have hdis : Disjoint (B + B) {m + M, m + m} := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
        have h1 : a ≤ M := Finset.le_max' B a ha
        have h2 : b ≤ M := Finset.le_max' B b hb
        have h3 := hB M hMB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with h | h <;> linarith [hB a ha, hB b hb]
      have hc : ({m + M, m + m} : Finset ℤ).card = 2 := by
        rw [Finset.card_pair]; have := hB M hMB; omega
      have := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdis, hc] at this
      omega

theorem upper (A : Finset ℤ) : 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  have hsub : A + A ⊆ A.sym2.image (Sym2.lift ⟨fun a b : ℤ => a + b, fun a b => add_comm a b⟩) := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
    refine Finset.mem_image.mpr ⟨s(a, b), ?_, by simp⟩
    simp [Finset.mem_sym2_iff, ha, hb]
  have h1 := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_sym2, Nat.choose_two_right] at h1
  have h2 : (A.card + 1) * (A.card + 1 - 1) / 2 * 2 = (A.card + 1) * (A.card + 1 - 1) :=
    Nat.div_mul_cancel (by
      have := Nat.even_mul_pred_self (A.card + 1)
      exact this.two_dvd)
  have : (A + A).card * 2 ≤ (A.card + 1) * (A.card + 1 - 1) := by
    calc (A + A).card * 2 ≤ (A.card + 1) * (A.card + 1 - 1) / 2 * 2 := Nat.mul_le_mul_right 2 h1
      _ = _ := h2
  simp at this
  nlinarith

end MO59432Aux

theorem solution : ∀ A : Finset ℤ, A.Nonempty →
    2 * A.card - 1 ≤ (A + A).card ∧ 2 * (A + A).card ≤ A.card * (A.card + 1) := by
  intro A hA
  exact ⟨by have := MO59432Aux.lower A hA; omega, MO59432Aux.upper A⟩
