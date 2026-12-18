-- Prove2me | solution 1 for Gambini2026.lem_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T06:30:54.016918+00:00
-- url     : https://prove2.me/submissions/4a8122bf-ee00-4c99-9220-3b9513b917b5

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false
namespace Gambini2026
open Finset Polynomial fwdDiff

def cc : ℕ → ℕ → ℚ
  | 0, k => if k = 0 then 1 else 0
  | N+1, 0 => cc N 0
  | N+1, k+1 => cc N (k+1) + N * cc N k

def SS (m N : ℕ) : ℚ := ∑ j ∈ range N, (j:ℚ)^m

def cm (N : ℕ) : ℕ → ℚ
  | 0 => 0
  | j+1 => cc N j

lemma cc_zero_right (N : ℕ) : cc N 0 = 1 := by
  induction N with
  | zero => simp [cc]
  | succ N ih => simp [cc, ih]

lemma cc_zero_of_lt : ∀ N k, N < k → cc N k = 0 := by
  intro N
  induction N with
  | zero => intro k hk; simp [cc]; omega
  | succ N ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [cc]
    rw [ih (k+1) (by omega), ih k (by omega)]; simp

lemma cc_succ (N j : ℕ) : cc (N+1) j = cc N j + N * cm N j := by
  cases j with
  | zero => simp [cc, cm]
  | succ j => simp [cc, cm]

lemma cc_stirling : ∀ N k, 1 ≤ N → k ≤ N → cc N k = (Nat.stirlingFirst N (N-k) : ℚ) := by
  intro N k hN
  induction N, hN using Nat.le_induction generalizing k with
  | base =>
    intro hk
    interval_cases k
    · simp [cc, Nat.stirlingFirst_self]
    · simp [cc, Nat.stirlingFirst_succ_zero]
  | succ N hN ih =>
    intro hk
    cases k with
    | zero => simp [cc_zero_right, Nat.stirlingFirst_self]
    | succ k =>
      rw [cc_succ, cm]
      have e : N + 1 - (k + 1) = N - k := by omega
      rw [e]
      by_cases hkN : k < N
      · obtain ⟨d, hd⟩ : ∃ d, N - k = d + 1 := ⟨N - k - 1, by omega⟩
        rw [hd, Nat.stirlingFirst_succ_succ]
        rw [ih (k+1) (by omega), ih k (by omega)]
        have e2 : N - (k+1) = d := by omega
        rw [e2, hd]; push_cast; ring
      · have hkN' : k = N := by omega
        subst hkN'
        rw [cc_zero_of_lt _ _ (by omega), ih k le_rfl]
        simp [Nat.stirlingFirst_succ_zero]
        obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        subst hm
        simp [Nat.stirlingFirst_succ_zero]

lemma tele (N k : ℕ) : ∑ i ∈ range (k+1), (-1:ℚ)^i * cc (N+1) (k-i) * (N:ℚ)^(i+1) = N * cc N k := by
  induction k with
  | zero => simp [cc, cc_zero_right]
  | succ k ih =>
    rw [sum_range_succ']
    have : ∑ i ∈ range (k+1), (-1:ℚ)^(i+1) * cc (N+1) (k+1-(i+1)) * (N:ℚ)^(i+1+1)
        = - N * ∑ i ∈ range (k+1), (-1:ℚ)^i * cc (N+1) (k-i) * (N:ℚ)^(i+1) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [show k + 1 - (i+1) = k - i by omega]; ring
    rw [this, ih, cc_succ]
    simp [cm]; ring

lemma cm_sum (N k : ℕ)
    (ih : ∀ k : ℕ, ((k:ℚ)+1) * cc N (k+1) = ∑ i ∈ range (k+1), (-1:ℚ)^i * cc N (k-i) * SS (i+1) N) :
    ∑ i ∈ range (k+1), (-1:ℚ)^i * cm N (k-i) * SS (i+1) N = k * cc N k := by
  cases k with
  | zero => simp [cm]
  | succ k =>
    rw [sum_range_succ]
    have e : ∑ x ∈ range (k + 1), (-1:ℚ)^x * cm N (k + 1 - x) * SS (x+1) N
        = ∑ x ∈ range (k + 1), (-1:ℚ)^x * cc N (k - x) * SS (x+1) N := by
      refine sum_congr rfl fun x hx => ?_
      have hx' := mem_range.mp hx
      rw [show k + 1 - x = (k - x) + 1 by omega, cm]
    rw [e, ← ih k]
    simp [cm]

lemma newton (N : ℕ) : ∀ k : ℕ, ((k:ℚ)+1) * cc N (k+1) = ∑ i ∈ range (k+1), (-1:ℚ)^i * cc N (k-i) * SS (i+1) N := by
  induction N with
  | zero =>
    intro k
    simp [cc, SS]
  | succ N ih =>
    intro k
    have h1 : ∀ i, SS (i+1) (N+1) = SS (i+1) N + (N:ℚ)^(i+1) := by
      intro i; simp [SS, sum_range_succ]
    have A : ∑ i ∈ range (k+1), (-1:ℚ)^i * cc (N+1) (k-i) * SS (i+1) (N+1)
        = ∑ i ∈ range (k+1), (-1:ℚ)^i * cc N (k-i) * SS (i+1) N
          + N * ∑ i ∈ range (k+1), (-1:ℚ)^i * cm N (k-i) * SS (i+1) N
          + ∑ i ∈ range (k+1), (-1:ℚ)^i * cc (N+1) (k-i) * (N:ℚ)^(i+1) := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [h1, cc_succ N (k-i)]; ring
    rw [A, ← ih k, cm_sum N k ih, tele, cc_succ N (k+1)]
    simp only [cm]
    push_cast; ring


noncomputable def Sp (m : ℕ) : ℚ[X] :=
  ∑ i ∈ range (m+1), C (_root_.bernoulli i * ((m+1).choose i : ℚ) / ((m:ℚ)+1)) * X^(m+1-i)

lemma Sp_eval (m N : ℕ) : (Sp m).eval (N:ℚ) = SS m N := by
  unfold Sp SS
  rw [sum_range_pow, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  push_cast
  ring

noncomputable def Q : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => C (1/((k:ℚ)+1)) * ∑ i : Fin (k+1), C ((-1:ℚ)^(i:ℕ)) * Q (k - i) * Sp (i+1)
decreasing_by all_goals (simp_wf)

lemma Q_succ (k : ℕ) : Q (k+1) = C (1/((k:ℚ)+1)) * ∑ i ∈ range (k+1), C ((-1:ℚ)^i) * Q (k - i) * Sp (i+1) := by
  rw [Q, Fin.sum_univ_eq_sum_range (fun i => C ((-1:ℚ)^i) * Q (k - i) * Sp (i+1))]

lemma Q_eval : ∀ k N : ℕ, (Q k).eval (N:ℚ) = cc N k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro N
    cases k with
    | zero => simp [Q, cc_zero_right]
    | succ k =>
      rw [Q_succ, eval_mul, eval_C, eval_finsetSum]
      have : ∑ i ∈ range (k+1), eval (N:ℚ) (C ((-1:ℚ)^i) * Q (k - i) * Sp (i+1))
          = ∑ i ∈ range (k+1), (-1:ℚ)^i * cc N (k-i) * SS (i+1) N := by
        refine sum_congr rfl fun i hi => ?_
        rw [eval_mul, eval_mul, eval_C, ih (k-i) (by have := mem_range.mp hi; omega), Sp_eval]
      rw [this, ← newton N k]
      field_simp

lemma P_eq_Q (k : ℕ) (P : ℚ[X])
    (hP : ∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) : P = Q k := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := (fun N : ℕ => (N:ℚ)) '' {N | k < N})
  · rintro _ ⟨N, hN, rfl⟩
    have hN' : k < N := hN
    show P.eval (N:ℚ) = (Q k).eval (N:ℚ)
    rw [hP N hN', Q_eval, cc_stirling N k (by omega) (by omega)]
  · apply Set.Infinite.image (Nat.cast_injective.injOn)
    exact Set.infinite_of_not_bddAbove (by
      rintro ⟨b, hb⟩
      have := hb (show max b k + 1 ∈ {N | k < N} by simp)
      omega)

lemma Sp_coeff_zero (m : ℕ) : (Sp m).coeff 0 = 0 := by
  unfold Sp
  rw [finsetSum_coeff]
  refine sum_eq_zero fun i hi => ?_
  rw [coeff_C_mul_X_pow]
  have := mem_range.mp hi
  rw [if_neg (by omega)]

lemma Sp_coeff_one (m : ℕ) : (Sp m).coeff 1 = _root_.bernoulli m := by
  unfold Sp
  rw [finsetSum_coeff]
  rw [sum_eq_single m]
  · rw [coeff_C_mul_X_pow, if_pos (by omega)]
    rw [show m + 1 = m + 1 from rfl, Nat.choose_succ_self_right]
    push_cast
    field_simp
  · intro i hi hne
    have := mem_range.mp hi
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma Sp_coeff_two (m : ℕ) : (Sp (m+1)).coeff 2 = ((m:ℚ)+1) / 2 * _root_.bernoulli m := by
  unfold Sp
  rw [finsetSum_coeff]
  rw [sum_eq_single m]
  · rw [coeff_C_mul_X_pow, if_pos (by omega)]
    have h2 : ((m + 1 + 1).choose m : ℚ) = ((m:ℚ)+2) * ((m:ℚ)+1) / 2 := by
      rw [Nat.choose_symm_of_eq_add (by omega : m + 1 + 1 = m + 2), Nat.cast_choose_two]
      push_cast; ring
    rw [h2]
    push_cast
    field_simp
    ring
  · intro i hi hne
    have := mem_range.mp hi
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr (by omega)) h


lemma mul_coeff_one' (p q : ℚ[X]) : (p*q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]

lemma mul_coeff_two' (p q : ℚ[X]) :
    (p*q).coeff 2 = p.coeff 0 * q.coeff 2 + p.coeff 1 * q.coeff 1 + p.coeff 2 * q.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.antidiagonal_succ]; ring

lemma term_coeff (a : ℚ) (q S : ℚ[X]) (n : ℕ) : (C a * q * S).coeff n = a * (q * S).coeff n := by
  rw [mul_assoc, coeff_C_mul]

lemma Q_coeff_zero (k : ℕ) : (Q k).coeff 0 = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [Q]
  | succ k =>
    rw [Q_succ, coeff_C_mul, finsetSum_coeff]
    rw [sum_eq_zero, mul_zero]; · simp
    intro i _
    rw [term_coeff, mul_coeff_zero, Sp_coeff_zero, mul_zero, mul_zero]

lemma Q_coeff_one (k : ℕ) : (Q (k+1)).coeff 1 = (-1:ℚ)^k * _root_.bernoulli (k+1) / ((k:ℚ)+1) := by
  rw [Q_succ, coeff_C_mul, finsetSum_coeff]
  rw [sum_eq_single k]
  · rw [term_coeff, mul_coeff_one', Sp_coeff_zero, Sp_coeff_one, Q_coeff_zero]
    simp
    ring
  · intro i hi hne
    have := mem_range.mp hi
    rw [term_coeff, mul_coeff_one', Sp_coeff_zero, Sp_coeff_one, Q_coeff_zero]
    rw [if_neg (by omega)]; simp
  · intro h; exact absurd (mem_range.mpr (by omega)) h



lemma Sp_natDegree_le (m : ℕ) : (Sp m).natDegree ≤ m+1 := by
  unfold Sp
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma Sp_coeff_top (m : ℕ) : (Sp m).coeff (m+1) = 1 / ((m:ℚ)+1) := by
  unfold Sp
  rw [finsetSum_coeff, sum_eq_single 0]
  · rw [coeff_C_mul_X_pow, if_pos (by omega)]
    simp
  · intro i hi hne
    rw [coeff_C_mul_X_pow, if_neg (by omega)]
  · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma Q_deg : ∀ k : ℕ, (Q k).natDegree ≤ 2*k ∧ (Q k).coeff (2*k) = 1 / ((2:ℚ)^k * (k.factorial : ℚ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  cases k with
  | zero => simp [Q]
  | succ k =>
    have hterm : ∀ i ∈ range (k+1), (C ((-1:ℚ)^i) * Q (k - i) * Sp (i+1)).natDegree ≤ 2*k + 2 - i := by
      intro i hi
      have hi' := mem_range.mp hi
      have h1 := natDegree_mul_le (p := C ((-1:ℚ)^i) * Q (k - i)) (q := Sp (i+1))
      have h2 := natDegree_mul_le (p := C ((-1:ℚ)^i)) (q := Q (k - i))
      have h3 := (ih (k-i) (by omega)).1
      have h4 := Sp_natDegree_le (i+1)
      rw [natDegree_C] at h2
      omega
    have hQ := Q_succ k
    constructor
    · rw [hQ]
      refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun i hi => ?_)
      have := hterm i hi
      omega
    · rw [hQ, coeff_C_mul, finsetSum_coeff, sum_eq_single 0]
      · rw [term_coeff]
        have hk := ih k (by omega)
        have e : 2 * (k+1) = 2*k + (1+1) := by ring
        simp only [Nat.sub_zero, zero_add]
        rw [e, coeff_mul_add_eq_of_natDegree_le hk.1 (Sp_natDegree_le 1)]
        rw [hk.2, Sp_coeff_top]
        simp only [pow_zero, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · intro i hi hne
        have hi' := mem_range.mp hi
        rw [term_coeff]
        have h1 := natDegree_mul_le (p := Q (k - i)) (q := Sp (i+1))
        have h3 := (ih (k-i) (by omega)).1
        have h4 := Sp_natDegree_le (i+1)
        rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
      · intro h; exact absurd (mem_range.mpr (by omega)) h

lemma eq_of_nat_eval (p q : ℚ[X]) (h : ∀ n : ℕ, p.eval (n:ℚ) = q.eval (n:ℚ)) : p = q := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.Infinite.mono (s := Set.range (fun N : ℕ => (N:ℚ)))
  · rintro _ ⟨N, rfl⟩; exact h N
  · exact Set.infinite_range_of_injective Nat.cast_injective

lemma int_poly (d : ℕ) (R : ℚ[X]) (hd : R.natDegree ≤ d) (hR : ∀ n : ℕ, ∃ z : ℤ, R.eval (n:ℚ) = z) :
    ∃ T : ℤ[X], T.map (Int.castRingHom ℚ) = C ((d.factorial : ℕ) : ℚ) * R := by
  choose zf hzf using hR
  have hint : ∀ k : ℕ, ∃ z : ℤ, ((fwdDiff (1:ℚ))^[k] R.eval) 0 = z := by
    intro k
    refine ⟨∑ j ∈ range (k+1), ((-1:ℤ)^(k-j) * (k.choose j : ℤ)) * zf j, ?_⟩
    rw [fwdDiff_iter_eq_sum_shift]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    rw [zsmul_eq_mul, zero_add, nsmul_eq_mul, mul_one, hzf]
    push_cast; ring
  choose a ha using hint
  have hzero : ∀ k : ℕ, d < k → ((fwdDiff (1:ℚ))^[k] R.eval) 0 = 0 := by
    intro k hk
    rw [Polynomial.fwdDiff_iter_eq_zero_of_degree_lt (by omega)]; rfl
  have hnewton : ∀ n : ℕ, R.eval (n:ℚ) = ∑ k ∈ range (d+1), (n.choose k : ℚ) * a k := by
    intro n
    have h := shift_eq_sum_fwdDiff_iter (1:ℚ) R.eval n 0
    rw [zero_add, nsmul_eq_mul, mul_one] at h
    rw [h]
    have e1 : ∑ k ∈ range (n+1), n.choose k • ((fwdDiff (1:ℚ))^[k] R.eval) 0
        = ∑ k ∈ range (n+d+1), n.choose k • ((fwdDiff (1:ℚ))^[k] R.eval) 0 := by
      refine sum_subset (range_subset_range.2 (by omega)) fun x _ hx => ?_
      rw [Nat.choose_eq_zero_of_lt (by simpa using hx)]; simp
    have e2 : ∑ k ∈ range (d+1), n.choose k • ((fwdDiff (1:ℚ))^[k] R.eval) 0
        = ∑ k ∈ range (n+d+1), n.choose k • ((fwdDiff (1:ℚ))^[k] R.eval) 0 := by
      refine sum_subset (range_subset_range.2 (by omega)) fun x _ hx => ?_
      rw [hzero x (by simpa using hx)]; simp
    rw [e1, ← e2]
    refine sum_congr rfl fun k _ => ?_
    rw [ha k, nsmul_eq_mul]
  refine ⟨∑ k ∈ range (d+1), C (a k * ((d.factorial / k.factorial : ℕ) : ℤ)) * descPochhammer ℤ k, ?_⟩
  apply eq_of_nat_eval
  intro n
  rw [Polynomial.map_sum, eval_finsetSum, eval_mul, eval_C, hnewton, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  rw [Polynomial.map_mul, Polynomial.map_C, descPochhammer_map, eval_mul, eval_C,
    descPochhammer_eval_eq_descFactorial]
  have hdiv : ((d.factorial / k.factorial : ℕ) : ℚ) * (k.factorial : ℚ) = (d.factorial : ℚ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega))]
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  simp only [eq_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  rw [← hdiv]; ring


lemma Q_coeff_two_even (m : ℕ) (hm : Even m) (hm2 : 2 ≤ m) :
    (Q (m+1)).coeff 2 = ((m:ℚ)+1) * _root_.bernoulli m / (2 * m) := by
  rw [Q_succ, coeff_C_mul, finsetSum_coeff, sum_range_succ]
  have hlast : (C ((-1:ℚ)^m) * Q (m - m) * Sp (m+1)).coeff 2 = ((m:ℚ)+1) / 2 * _root_.bernoulli m := by
    rw [term_coeff, mul_coeff_two', Sp_coeff_zero, Sp_coeff_two, Sp_coeff_one, Nat.sub_self,
      Q_coeff_zero]
    have h0 : (Q 0).coeff 1 = 0 := by simp [Q, coeff_one]
    simp [h0, hm.neg_one_pow]
  have key : ∀ i ∈ range m, (C ((-1:ℚ)^i) * Q (m - i) * Sp (i+1)).coeff 2
      = - (_root_.bernoulli (m - i) * _root_.bernoulli (i+1) / ((m - i : ℕ) : ℚ)) := by
    intro i hi
    have hik := mem_range.mp hi
    obtain ⟨j, hj⟩ : ∃ j, m - i = j + 1 := ⟨m - i - 1, by omega⟩
    rw [term_coeff, mul_coeff_two', Sp_coeff_zero, Sp_coeff_one, Q_coeff_zero, hj, Q_coeff_one]
    have e1 : (-1:ℚ)^i * (-1)^j = -1 := by
      rw [← pow_add]
      have : i + j = m - 1 := by omega
      rw [this]
      obtain ⟨t, ht⟩ := hm
      rw [show m - 1 = 2 * (t - 1) + 1 by omega, pow_succ, pow_mul]; simp
    have e2 : ((j + 1 : ℕ) : ℚ) = (j:ℚ) + 1 := by push_cast; ring
    rw [e2]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_mul, add_zero, zero_add, mul_zero]
    have : (-1:ℚ)^i * ((-1) ^ j * _root_.bernoulli (j + 1) / ((j:ℚ) + 1) * _root_.bernoulli (i + 1))
        = ((-1:ℚ)^i * (-1)^j) * (_root_.bernoulli (j + 1) * _root_.bernoulli (i + 1) / ((j:ℚ) + 1)) := by ring
    rw [this, e1]; ring
  rw [sum_congr rfl key, sum_neg_distrib, hlast]
  rw [sum_eq_add_of_mem 0 (m-1) (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega)]
  · have hB1 : _root_.bernoulli 1 = -1/2 := _root_.bernoulli_one
    have hm0 : (m:ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    have e3 : m - (m - 1) = 1 := by omega
    have e4 : m - 1 + 1 = m := by omega
    simp only [Nat.sub_zero, zero_add, e3, e4, hB1]
    simp
    field_simp
    ring
  · intro c hc hne
    have hc' := mem_range.mp hc
    have h1 : c ≠ 0 := hne.1
    have h2 : c ≠ m - 1 := hne.2
    rcases Nat.even_or_odd (m - c) with he | ho
    · have : Odd (c+1) := by
        obtain ⟨t, ht⟩ := hm; obtain ⟨s, hs⟩ := he; exact ⟨c / 2, by omega⟩
      rw [bernoulli_eq_zero_of_odd this (by omega)]; simp
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]; simp

lemma natDegree_Q (k : ℕ) : (Q k).natDegree = 2*k := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (Q_deg k).1 ?_
  rw [(Q_deg k).2]
  have : ((2:ℚ)^k * (k.factorial : ℚ)) ≠ 0 := by positivity
  simpa using this


theorem main (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial ℚ, P.natDegree = 2 * k ∧
      (∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) ∧
      (∀ i : ℕ, i ≤ k → P.eval (i : ℚ) = 0) ∧
      (∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = Polynomial.C ((2 * k).factorial : ℚ) * P) ∧
      (Even k → P.coeff 0 = 0 ∧ P.coeff 1 = -_root_.bernoulli k / k) ∧
      (Odd k → 3 ≤ k → P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
        P.coeff 2 = k * _root_.bernoulli (k - 1) / (2 * (k - 1))) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hc0 : (Q (k'+1)).coeff 0 = 0 := by rw [Q_coeff_zero]; simp
  refine ⟨Q (k'+1), natDegree_Q _, ?_, ?_, ?_, ?_, ?_⟩
  · intro N hN
    rw [Q_eval, cc_stirling N (k'+1) (by omega) (by omega)]
  · intro i hi
    rw [Q_eval]
    rcases Nat.lt_or_ge i (k'+1) with h | h
    · exact cc_zero_of_lt _ _ h
    · have : i = k'+1 := by omega
      subst this
      rw [cc_stirling _ _ (by omega) le_rfl]
      simp [Nat.stirlingFirst_succ_zero]
  · refine int_poly (2*(k'+1)) (Q (k'+1)) (natDegree_Q _).le fun n => ?_
    rw [Q_eval]
    rcases Nat.lt_or_ge n (k'+1) with h | h
    · exact ⟨0, by rw [cc_zero_of_lt _ _ h]; simp⟩
    · exact ⟨(Nat.stirlingFirst n (n - (k'+1)) : ℤ), by rw [cc_stirling n (k'+1) (by omega) h]; simp⟩
  · intro hev
    refine ⟨hc0, ?_⟩
    have hodd : Odd k' := by
      rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    rw [Q_coeff_one, hodd.neg_one_pow]
    push_cast; ring
  · intro hodd h3
    have hev : Even k' := by
      rcases hodd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    refine ⟨hc0, ?_, ?_⟩
    · rw [Q_coeff_one, bernoulli_eq_zero_of_odd hodd (by omega)]; simp
    · rw [Q_coeff_two_even k' hev (by omega)]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring

end Gambini2026

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial ℚ, P.natDegree = 2 * k ∧
      (∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) ∧
      (∀ i : ℕ, i ≤ k → P.eval (i : ℚ) = 0) ∧
      (∃ Q : Polynomial ℤ, Q.map (Int.castRingHom ℚ) = Polynomial.C ((2 * k).factorial : ℚ) * P) ∧
      (Even k → P.coeff 0 = 0 ∧ P.coeff 1 = -bernoulli k / k) ∧
      (Odd k → 3 ≤ k → P.coeff 0 = 0 ∧ P.coeff 1 = 0 ∧
        P.coeff 2 = k * bernoulli (k - 1) / (2 * (k - 1))) :=
  Gambini2026.main k hk
