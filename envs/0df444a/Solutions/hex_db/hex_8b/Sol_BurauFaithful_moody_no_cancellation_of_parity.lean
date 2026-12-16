-- Prove2me | solution 1 for BurauFaithful.moody_no_cancellation_of_parity
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:07:29.199485+00:00
-- url     : https://prove2.me/submissions/1c961659-0d79-432d-b2aa-2c8250dafb20

import Mathlib

open LaurentPolynomial

namespace ParityAux

noncomputable def monoSum (L : List (ℤ × ℤ)) : LaurentPolynomial ℤ :=
  (L.map fun p => C p.1 * T p.2).sum

lemma coeff_C_mul_T' (a n k : ℤ) :
    (C a * T n : LaurentPolynomial ℤ).coeff k = if n = k then a else 0 := by
  rw [← single_eq_C_mul_T]
  exact Finsupp.single_apply

lemma coeff_monoSum (L : List (ℤ × ℤ)) (k : ℤ) :
    (monoSum L).coeff k = ((L.filter fun p => p.2 = k).map Prod.fst).sum := by
  induction L with
  | nil => simp [monoSum]
  | cons a L ih =>
    simp only [monoSum, List.map_cons, List.sum_cons] at ih ⊢
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_C_mul_T']
    by_cases h : a.2 = k
    · simp [h]
    · simp [h]

lemma negOnePow_natAbs_sub (a b : ℤ) :
    ((-1 : ℤ) ^ (a - b).natAbs) = (-1) ^ a.natAbs * (-1) ^ b.natAbs := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
  · rw [(Int.natAbs_even.mpr (ha.sub hb)).neg_one_pow, (Int.natAbs_even.mpr ha).neg_one_pow,
      (Int.natAbs_even.mpr hb).neg_one_pow]; norm_num
  · rw [(Int.natAbs_odd.mpr (ha.sub_odd hb)).neg_one_pow, (Int.natAbs_even.mpr ha).neg_one_pow,
      (Int.natAbs_odd.mpr hb).neg_one_pow]; norm_num
  · rw [(Int.natAbs_odd.mpr (ha.sub_even hb)).neg_one_pow, (Int.natAbs_odd.mpr ha).neg_one_pow,
      (Int.natAbs_even.mpr hb).neg_one_pow]; norm_num
  · rw [(Int.natAbs_even.mpr (ha.sub_odd hb)).neg_one_pow, (Int.natAbs_odd.mpr ha).neg_one_pow,
      (Int.natAbs_odd.mpr hb).neg_one_pow]; norm_num

def inv (p : ℤ × ℤ) : ℤ := p.1 * (-1) ^ p.2.natAbs

theorem parity_core (L : List (ℤ × ℤ)) (hne : L ≠ [])
    (hsign : ∀ p ∈ L, p.1 = 1 ∨ p.1 = -1)
    (hpar : L.IsChain fun p q => q.1 = (-1) ^ (q.2 - p.2).natAbs * p.1) :
    (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1) ∧ monoSum L ≠ 0 := by
  have hinv : L.IsChain fun p q => inv p = inv q := by
    refine hpar.imp fun p q h => ?_
    simp only [inv, h, negOnePow_natAbs_sub]
    have hq : ((-1 : ℤ) ^ q.2.natAbs) * (-1) ^ q.2.natAbs = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (-(p.1 * (-1) ^ p.2.natAbs)) * hq
  have hpw : L.Pairwise fun p q => inv p = inv q :=
    List.isChain_iff_pairwise.mp hinv
  have hall : ∀ p ∈ L, ∀ q ∈ L, inv p = inv q := by
    exact List.Pairwise.forall_of_forall_of_flip (fun _ _ => rfl) hpw
      (hpw.imp fun h => h.symm)
  have hA : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1 := by
    intro p hp q hq h
    have := hall p hp q hq
    simp only [inv, h] at this
    have hu : ((-1 : ℤ) ^ q.2.natAbs) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_right_cancel₀ hu this
  refine ⟨hA, ?_⟩
  obtain ⟨a, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  intro h0
  have hc := congrArg (fun f => f.coeff a.2) h0
  simp only [coeff_monoSum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  set F := (a :: L').filter fun p => p.2 = a.2 with hF
  have hmap : F.map Prod.fst = List.replicate F.length a.1 := by
    rw [List.eq_replicate_iff]
    refine ⟨by simp, fun b hb => ?_⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
    have hpm := List.mem_filter.mp hp
    exact hA p hpm.1 a (List.mem_cons_self) (by simpa using hpm.2)
  rw [hmap, List.sum_replicate, nsmul_eq_mul] at hc
  have hlen : 0 < F.length := List.length_pos_of_mem (List.mem_filter.mpr ⟨List.mem_cons_self, by simp⟩)
  rcases hsign a List.mem_cons_self with h1 | h1 <;> rw [h1] at hc <;> omega

end ParityAux

open LaurentPolynomial in
theorem solution (L : List (ℤ × ℤ)) (hne : L ≠ [])
    (hsign : ∀ p ∈ L, p.1 = 1 ∨ p.1 = -1)
    (hpar : L.IsChain fun p q => q.1 = (-1) ^ (q.2 - p.2).natAbs * p.1) :
    (∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p.1 = q.1) ∧
      (L.map fun p => (C p.1 * T p.2 : LaurentPolynomial ℤ)).sum ≠ 0 :=
  ParityAux.parity_core L hne hsign hpar
