-- Prove2me | solution 1 for LefebvreLemmas.comb_four_mul_sum_card_inter
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-04T08:38:16.837742+00:00
-- url     : https://prove2.me/submissions/051251a7-c4f4-4a98-b0a8-3fdc053524b3

import Mathlib

set_option autoImplicit false

private lemma card_mem (n : ℕ) (x : Fin n) :
    2 * (Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card = 2 ^ n := by
  have hbij : (Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card
      = (Finset.univ.filter (fun A : Finset (Fin n) => ¬ x ∈ A)).card := by
    refine Finset.card_nbij' (fun A => A.erase x) (fun A => insert x A) ?_ ?_ ?_ ?_
    · intro A _
      simp
    · intro A _
      simp
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA
      exact Finset.insert_erase hA
    · intro A hA
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hA
      exact Finset.erase_insert hA
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Finset (Fin n)))) (fun A => x ∈ A)
  rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at htot
  omega

theorem solution (n : ℕ) :
    4 * ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), (A ∩ B).card = n * 4 ^ n := by
  have hcard : ∀ A B : Finset (Fin n), (A ∩ B).card
      = ∑ x, (if x ∈ A then 1 else 0) * (if x ∈ B then 1 else 0) := by
    intro A B
    have : ∀ x : Fin n, (if x ∈ A then 1 else 0) * (if x ∈ B then 1 else 0)
        = if x ∈ A ∩ B then 1 else 0 := by
      intro x
      by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
    rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_boole]
    congr 1
    ext x
    simp
  simp_rw [hcard]
  rw [Finset.sum_congr rfl fun A _ => Finset.sum_comm, Finset.sum_comm]
  simp_rw [← Finset.sum_mul_sum, Finset.sum_boole, Nat.cast_id, Finset.mul_sum]
  have hx : ∀ x : Fin n, 4 * ((Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card
      * (Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card) = 4 ^ n := by
    intro x
    have h := card_mem n x
    calc _ = (2 * (Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card)
          * (2 * (Finset.univ.filter (fun A : Finset (Fin n) => x ∈ A)).card) := by ring
      _ = 2 ^ n * 2 ^ n := by rw [h]
      _ = 4 ^ n := by rw [← mul_pow]; norm_num
  rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
