-- Prove2me | solution 1 for CharPSComp.eq_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:51:36.207534+00:00
-- url     : https://prove2.me/submissions/63753d63-530d-4c5a-bde6-52b7daec557f

import Mathlib
import Definitions.hex_a0.hex_68.Def_CharPSComp_J

open Polynomial

namespace CharPSComp

theorem eq1_coeff_trunc {R : Type*} [CommRing R] (u : ℕ) (F : R[X]) (n : ℕ) :
    (trunc u F).coeff n = if n < u then F.coeff n else 0 := by
  simp [trunc, finsetSum_coeff]

theorem eq1_trunc_eq_iff {R : Type*} [CommRing R] (u : ℕ) (A B : R[X]) :
    trunc u A = trunc u B ↔ ∀ n < u, A.coeff n = B.coeff n := by
  constructor
  · intro h n hn
    have := congrArg (fun F => F.coeff n) h
    simpa [eq1_coeff_trunc, hn] using this
  · intro h
    ext n
    rw [eq1_coeff_trunc, eq1_coeff_trunc]
    split_ifs with hn
    · exact h n hn
    · rfl

theorem eq1_trunc_eq_iff_dvd {R : Type*} [CommRing R] (u : ℕ) (A B : R[X]) :
    trunc u A = trunc u B ↔ X ^ u ∣ A - B := by
  rw [eq1_trunc_eq_iff, X_pow_dvd_iff]
  simp [coeff_sub, sub_eq_zero]

theorem eq1_trunc_trunc {R : Type*} [CommRing R] (u : ℕ) (A : R[X]) :
    trunc u (trunc u A) = trunc u A := by
  rw [eq1_trunc_eq_iff]
  intro n hn
  simp [eq1_coeff_trunc, hn]

theorem eq1_coeff_Phi {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (A : R[X]) (n : ℕ) :
    (Phi k A).coeff n = A.coeff n ^ k := by
  simp only [Phi, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp only [if_true]
  · intro b _ hb; simp [Ne.symm hb]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_pow (by omega)]
    simp

/-- The accepted proof of `CharPSComp.lemma_1`, inlined. -/
theorem eq1_lemma1 {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (n : ℕ) (g : R[X])
    (i j v : ℕ) (hu : Npow p n / p ^ i = p ^ j * v) :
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
  · rw [eq1_trunc_eq_iff]
    intro m hm
    rw [hpow, coeff_map, coeff_expand hk, coeff_expand hk]
    split_ifs with hd
    · obtain ⟨q, rfl⟩ := hd
      rw [Nat.mul_div_cancel_left _ hk]
      have hq : q < v := by
        rw [hu] at hm; exact (Nat.mul_lt_mul_left hk).mp hm
      have hq' : q < Npow p n / p ^ i := by rw [hu]; nlinarith
      simp only [gamma, eq1_coeff_trunc, hq', hv', hq, if_true]
      rw [eq1_coeff_Phi _ hw1, eq1_coeff_Phi _ (by nlinarith), iterateFrobenius_def, pow_mul]
    · simp
  · intro B C'
    rw [eq1_trunc_eq_iff, eq1_trunc_eq_iff]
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

theorem eq1_coeff_strided {R : Type*} [CommRing R] (f : R[X]) (m w t : ℕ) (hw : 1 ≤ w)
    (n : ℕ) : (strided f m w t).coeff n = if t + w * n < m then f.coeff (t + w * n) else 0 := by
  simp only [strided, finsetSum_coeff]
  rw [Finset.sum_eq_single n]
  · split_ifs <;> simp
  · intro b _ hb; split_ifs <;> simp [Ne.symm hb]
  · intro h
    simp only [Finset.mem_range, not_lt] at h
    have : ¬ t + w * n < m := by nlinarith
    simp [this]

/-- Splitting the index `i = r + k i'` of the strided polynomial. -/
theorem eq1_strided_split {R : Type*} [CommRing R] (f : R[X]) (m w k t : ℕ) (hw : 1 ≤ w)
    (hk : 1 ≤ k) :
    strided f m w t
      = ∑ r ∈ Finset.range k, X ^ r * expand R k (strided f m (w * k) (t + w * r)) := by
  ext n
  rw [eq1_coeff_strided f m w t hw, finsetSum_coeff]
  rw [Finset.sum_eq_single (n % k)]
  · rw [coeff_X_pow_mul', if_pos (Nat.mod_le n k)]
    have hd : n - n % k = k * (n / k) := by
      have := Nat.div_add_mod n k; omega
    rw [hd, coeff_expand_mul' (by omega), eq1_coeff_strided _ _ _ _ (by nlinarith)]
    have he : t + w * (n % k) + w * k * (n / k) = t + w * n := by
      conv_rhs => rw [← Nat.mod_add_div n k]
      ring
    rw [he]
  · intro r hr hne
    rw [coeff_X_pow_mul']
    split_ifs with hrn
    · rw [coeff_expand (by omega)]
      split_ifs with hdv
      · exfalso
        obtain ⟨c, hc⟩ := hdv
        apply hne
        have hn : n = r + k * c := by omega
        rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · rfl
    · rfl
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.mod_lt n (by omega))) h

theorem eq1_dvd_comp_sub {R : Type*} [CommRing R] (S a b : R[X]) :
    a - b ∣ S.comp a - S.comp b := by
  have := sub_dvd_eval_sub a b (S.map C)
  simpa [eval_map, comp] using this

end CharPSComp

open CharPSComp in
theorem solution {R : Type*} [CommRing R] [Nontrivial R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (f g : R[X]) (hf : f.degree < m) (hg : g.degree < n)
    (i j : ℕ) (hwk : p ^ i * p ^ j ∣ Npow p n) (t : ℕ) (ht : t < p ^ i) :
    trunc (Npow p n / p ^ i) (J (Npow p n) m (p ^ i) t f g)
      = trunc (Npow p n / p ^ i)
          (∑ r ∈ Finset.range (p ^ j), (gamma (Npow p n) (p ^ i) g) ^ r
            * expand R (p ^ j) (J (Npow p n) m (p ^ i * p ^ j) (t + p ^ i * r) f g)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hk : 1 ≤ p ^ j := pow_pos hp j
  have hw : 1 ≤ p ^ i := pow_pos hp i
  obtain ⟨c, hc⟩ := hwk
  have hu : Npow p n / p ^ i = p ^ j * c := by
    rw [hc, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hv : Npow p n / (p ^ i * p ^ j) = c := by
    rw [hc, Nat.mul_div_cancel_left _ (by positivity)]
  obtain ⟨L1, L2⟩ := eq1_lemma1 p n g i j c hu
  set N := Npow p n
  set u := N / p ^ i
  set γ := gamma N (p ^ i) g
  set γ' := gamma N (p ^ i * p ^ j) g
  rw [J, eq1_trunc_trunc, eq1_trunc_eq_iff_dvd]
  rw [eq1_strided_split f m (p ^ i) (p ^ j) t hw hk, Polynomial.sum_comp, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro r _
  set S := strided f m (p ^ i * p ^ j) (t + p ^ i * r)
  have h1 : (X ^ r * expand R (p ^ j) S).comp γ = γ ^ r * S.comp (γ ^ p ^ j) := by
    rw [mul_comp, X_pow_comp, expand_eq_comp_X_pow, comp_assoc, X_pow_comp]
  rw [h1, ← mul_sub]
  apply dvd_mul_of_dvd_right
  have h2 : X ^ u ∣ S.comp (γ ^ p ^ j) - S.comp (expand R (p ^ j) γ') :=
    ((eq1_trunc_eq_iff_dvd _ _ _).mp L1).trans (eq1_dvd_comp_sub S _ _)
  have h3 : X ^ u ∣ S.comp (expand R (p ^ j) γ') - expand R (p ^ j) (J N m (p ^ i * p ^ j) (t + p ^ i * r) f g) := by
    have he : S.comp (expand R (p ^ j) γ') = expand R (p ^ j) (S.comp γ') := by
      rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, comp_assoc]
    rw [he, ← eq1_trunc_eq_iff_dvd]
    apply (L2 _ _).mp
    rw [J, hv, eq1_trunc_trunc]
  have := dvd_add h2 h3
  rwa [sub_add_sub_cancel] at this
