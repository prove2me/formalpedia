-- Prove2me | solution 1 for CharPSComp.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:34:17.001264+00:00
-- url     : https://prove2.me/submissions/39e72e55-1b6c-4431-b738-ac57e5e35bd6

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

namespace CharPSComp

theorem coeff_trunc' {R : Type*} [CommRing R] (u : ℕ) (F : R[X]) (n : ℕ) :
    (trunc u F).coeff n = if n < u then F.coeff n else 0 := by
  simp [trunc, finsetSum_coeff]

theorem trunc_eq_iff' {R : Type*} [CommRing R] (u : ℕ) (A B : R[X]) :
    trunc u A = trunc u B ↔ ∀ n < u, A.coeff n = B.coeff n := by
  constructor
  · intro h n hn
    have := congrArg (fun F => F.coeff n) h
    simpa [coeff_trunc', hn] using this
  · intro h
    ext n
    rw [coeff_trunc', coeff_trunc']
    split_ifs with hn
    · exact h n hn
    · rfl

theorem coeff_Phi' {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (A : R[X]) (n : ℕ) :
    (Phi k A).coeff n = A.coeff n ^ k := by
  simp only [Phi, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp only [if_true]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (by omega)]
    simp

end CharPSComp

open CharPSComp in
theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (hn : 1 ≤ n) (g : R[X]) (hg : g.degree < n)
    (i j v : ℕ) (hw : p ^ i ∣ Npow p n) (hu : Npow p n / p ^ i = p ^ j * v) (hv : 1 ≤ v) :
    trunc (Npow p n / p ^ i) ((gamma (Npow p n) (p ^ i) g) ^ (p ^ j))
        = trunc (Npow p n / p ^ i) (expand R (p ^ j) (gamma (Npow p n) (p ^ i * p ^ j) g)) ∧
      ∀ B C' : R[X], trunc v B = trunc v C' ↔
        trunc (Npow p n / p ^ i) (expand R (p ^ j) B)
          = trunc (Npow p n / p ^ i) (expand R (p ^ j) C') := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk : 0 < p ^ j := pow_pos hp j
  have hw1 : 1 ≤ p ^ i := pow_pos hp i
  have hv' : Npow p n / (p ^ i * p ^ j) = v := by
    rw [← Nat.div_div_eq_div_mul, hu, Nat.mul_div_cancel_left _ hk]
  have hpow : ∀ F : R[X], F ^ p ^ j = map (iterateFrobenius R p j) (expand R (p ^ j) F) :=
    fun F => (map_iterateFrobenius_expand p F j).symm
  constructor
  · rw [trunc_eq_iff']
    intro m hm
    rw [hpow, coeff_map, coeff_expand hk, coeff_expand hk]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hk]
      have hq : q < v := by
        rw [hu] at hm; exact (Nat.mul_lt_mul_left hk).mp hm
      have hq' : q < Npow p n / p ^ i := by rw [hu]; nlinarith
      simp only [gamma, coeff_trunc', hq', hv', hq, if_true]
      rw [coeff_Phi' _ hw1, coeff_Phi' _ (by nlinarith), iterateFrobenius_def, pow_mul]
    · simp
  · intro B C'
    rw [trunc_eq_iff', trunc_eq_iff']
    constructor
    · intro h m hm
      rw [coeff_expand hk, coeff_expand hk]
      split_ifs with hd
      · obtain ⟨q, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left _ hk]
        rw [hu] at hm
        exact h q ((Nat.mul_lt_mul_left hk).mp hm)
      · rfl
    · intro h q hq
      have := h (p ^ j * q) (by rw [hu]; exact (Nat.mul_lt_mul_left hk).mpr hq)
      rwa [coeff_expand_mul' hk, coeff_expand_mul' hk] at this
