-- Prove2me | solution 1 for Gambini2026.lem_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T06:23:56.578816+00:00
-- url     : https://prove2.me/submissions/97cbc418-bb0e-4e0c-9d32-14ab4c7f3be4

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib
set_option autoImplicit false
namespace Gambini2026
open Finset Polynomial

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

lemma Q_coeff_two (k : ℕ) (hk : Odd k) (hk3 : 3 ≤ k) :
    (Q (k+1)).coeff 2 = 1 / ((k:ℚ)+1) *
      ∑ i ∈ range k, _root_.bernoulli (k - i) * _root_.bernoulli (i+1) / ((k - i : ℕ):ℚ) := by
  rw [Q_succ, coeff_C_mul, finsetSum_coeff]
  congr 1
  have hB : _root_.bernoulli k = 0 := bernoulli_eq_zero_of_odd hk (by omega)
  have hk1 : Even (k-1) := by
    obtain ⟨m, hm⟩ := hk; exact ⟨m, by omega⟩
  rw [sum_range_succ]
  have hlast : (C ((-1:ℚ)^k) * Q (k - k) * Sp (k+1)).coeff 2 = 0 := by
    rw [term_coeff, mul_coeff_two', Sp_coeff_zero, Sp_coeff_two, hB]
    have h0 : (Q 0).coeff 1 = 0 := by simp [Q, coeff_one]
    simp [h0]
  rw [hlast, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hik := mem_range.mp hi
  obtain ⟨j, hj⟩ : ∃ j, k - i = j + 1 := ⟨k - i - 1, by omega⟩
  rw [term_coeff, mul_coeff_two', Sp_coeff_zero, Sp_coeff_one, Q_coeff_zero, hj, Q_coeff_one]
  have e1 : (-1:ℚ)^i * (-1)^j = 1 := by
    rw [← pow_add]
    have : i + j = k - 1 := by omega
    rw [this]; exact hk1.neg_one_pow
  have e2 : ((j + 1 : ℕ) : ℚ) = (j:ℚ) + 1 := by push_cast; ring
  rw [e2]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, zero_mul, add_zero, zero_add, mul_zero]
  have : (-1:ℚ)^i * ((-1) ^ j * _root_.bernoulli (j + 1) / ((j:ℚ) + 1) * _root_.bernoulli (i + 1))
      = ((-1:ℚ)^i * (-1)^j) * (_root_.bernoulli (j + 1) * _root_.bernoulli (i + 1) / ((j:ℚ) + 1)) := by ring
  rw [this, e1, one_mul]


lemma beta_eq (k : ℕ) (hk : 1 ≤ k) :
    betaK (k+1) = 1 / ((k:ℚ)+1) *
      ∑ i ∈ range k, _root_.bernoulli (k - i) * _root_.bernoulli (i+1) / ((k - i : ℕ):ℚ) := by
  unfold betaK
  rw [show k + 1 - 1 = k by omega]
  set F : ℕ → ℚ := fun a => _root_.bernoulli a * _root_.bernoulli (k + 1 - a) with hF
  have hterm : ∀ a ∈ Icc 1 k, _root_.bernoulli a * _root_.bernoulli (k + 1 - a) / ((a:ℚ) * (((k+1:ℕ):ℚ) - a))
      = 1 / ((k:ℚ)+1) * (F a / a + F a / ((k + 1 - a : ℕ):ℚ)) := by
    intro a ha
    have ha' := mem_Icc.mp ha
    have h1 : (a:ℚ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have h2 : ((k + 1 - a : ℕ):ℚ) ≠ 0 := by exact_mod_cast (by omega : k + 1 - a ≠ 0)
    have h3 : ((k+1:ℕ):ℚ) - a = ((k + 1 - a : ℕ):ℚ) := by
      rw [Nat.cast_sub (by omega)]
    have h4 : (k:ℚ) + 1 ≠ 0 := by positivity
    rw [h3]
    simp only [hF]
    have h5 : (a:ℚ) + ((k + 1 - a : ℕ):ℚ) = (k:ℚ) + 1 := by
      rw [← h3]; push_cast; ring
    field_simp
    rw [← h5]; ring
  have hrefl : ∑ a ∈ Icc 1 k, F a / a = ∑ a ∈ Icc 1 k, F a / ((k + 1 - a : ℕ):ℚ) := by
    refine sum_nbij' (fun a => k + 1 - a) (fun a => k + 1 - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; have := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; have := mem_Icc.mp ha; exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a ha; have := mem_Icc.mp ha; omega
    · intro a ha; have := mem_Icc.mp ha; omega
    · intro a ha
      have := mem_Icc.mp ha
      simp only [hF]
      rw [show k + 1 - (k + 1 - a) = a by omega, mul_comm]
  rw [sum_congr rfl hterm, ← mul_sum, sum_add_distrib, hrefl]
  have hconv : ∑ a ∈ Icc 1 k, F a / ((k + 1 - a : ℕ):ℚ)
      = ∑ i ∈ range k, _root_.bernoulli (k - i) * _root_.bernoulli (i+1) / ((k - i : ℕ):ℚ) := by
    rw [show Icc 1 k = Ico 1 (k+1) from rfl, sum_Ico_eq_sum_range, show k + 1 - 1 = k by omega]
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [hF]
    rw [show k + 1 - (1 + i) = k - i by omega, add_comm 1 i, mul_comm]
  rw [hconv]; ring


def Zp (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {x | padicNorm p x ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    rw [padicNorm.mul]
    exact mul_le_one₀ ha (padicNorm.nonneg _) hb
  one_mem' := by simp [padicNorm.one]
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq] at *
    exact padicNorm.nonarchimedean.trans (max_le ha hb)
  zero_mem' := by simp [padicNorm.zero]
  neg_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rwa [padicNorm.neg]

lemma mem_Zp {p : ℕ} [Fact p.Prime] {x : ℚ} : x ∈ Zp p ↔ padicNorm p x ≤ 1 := Iff.rfl

lemma natCast_mem_Zp {p : ℕ} [Fact p.Prime] (n : ℕ) : (n:ℚ) ∈ Zp p := natCast_mem (Zp p) n

lemma inv_mem_Zp {p : ℕ} [hp : Fact p.Prime] (n : ℕ) (h1 : 1 ≤ n) (h2 : n < p) :
    (1 / (n:ℚ)) ∈ Zp p := by
  rw [mem_Zp, padicNorm.div, padicNorm.one]
  have : padicNorm p (n:ℚ) = 1 := by
    rw [padicNorm.nat_eq_one_iff]
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  rw [this]; simp

lemma bern_mem_Zp {p : ℕ} [hp : Fact p.Prime] : ∀ j : ℕ, j + 2 ≤ p → _root_.bernoulli j ∈ Zp p := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp [(Zp p).one_mem]
    · have h := _root_.sum_bernoulli (j+1)
      rw [if_neg (by omega), sum_range_succ] at h
      rw [Nat.choose_succ_self_right] at h
      have hB : _root_.bernoulli j = - (1 / ((j:ℚ)+1)) * ∑ i ∈ range j, ((j+1).choose i : ℚ) * _root_.bernoulli i := by
        have : ((j:ℚ)+1) ≠ 0 := by positivity
        field_simp
        push_cast at h
        linarith
      rw [hB]
      refine (Zp p).mul_mem ((Zp p).neg_mem ?_) ((Zp p).sum_mem fun i hi => ?_)
      · have := inv_mem_Zp (p := p) (j+1) (by omega) (by omega)
        simpa using this
      · exact (Zp p).mul_mem (natCast_mem_Zp _) (ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega))

lemma Sp_lifts {p : ℕ} [hp : Fact p.Prime] (m : ℕ) (hm : m + 2 ≤ p) : Sp m ∈ lifts (Zp p).subtype := by
  unfold Sp
  refine Subsemiring.sum_mem _ fun i hi => ?_
  have hi' := mem_range.mp hi
  refine Subsemiring.mul_mem _ ?_ (X_pow_mem_lifts _ _)
  have hmem : (_root_.bernoulli i * ((m+1).choose i : ℚ) / ((m:ℚ)+1)) ∈ Zp p := by
    have h1 : (_root_.bernoulli i * ((m+1).choose i : ℚ) / ((m:ℚ)+1))
        = _root_.bernoulli i * ((m+1).choose i : ℚ) * (1 / ((m+1 : ℕ):ℚ)) := by push_cast; ring
    rw [h1]
    exact (Zp p).mul_mem ((Zp p).mul_mem (bern_mem_Zp i (by omega)) (natCast_mem_Zp _))
      (inv_mem_Zp (m+1) (by omega) (by omega))
  have := C_mem_lifts (Zp p).subtype ⟨_, hmem⟩
  simpa using this

lemma Q_lifts {p : ℕ} [hp : Fact p.Prime] : ∀ K : ℕ, K + 2 ≤ p → Q K ∈ lifts (Zp p).subtype := by
  intro K
  induction K using Nat.strong_induction_on with
  | _ K ih =>
    intro hK
    cases K with
    | zero => simpa [Q] using (Subsemiring.one_mem _)
    | succ k =>
      rw [Q_succ]
      refine Subsemiring.mul_mem _ ?_ (Subsemiring.sum_mem _ fun i hi => ?_)
      · have hmem : (1 / ((k:ℚ)+1)) ∈ Zp p := by
          have := inv_mem_Zp (p := p) (k+1) (by omega) (by omega)
          simpa using this
        have := C_mem_lifts (Zp p).subtype ⟨_, hmem⟩
        simpa using this
      · have hi' := mem_range.mp hi
        refine Subsemiring.mul_mem _ (Subsemiring.mul_mem _ ?_ (ih (k - i) (by omega) (by omega)))
          (Sp_lifts (i+1) (by omega))
        have hmem : ((-1:ℚ)^i) ∈ Zp p := (Zp p).pow_mem ((Zp p).neg_mem (Zp p).one_mem) i
        have := C_mem_lifts (Zp p).subtype ⟨_, hmem⟩
        simpa using this

lemma padicValRat_nonneg_of_mem {p : ℕ} [hp : Fact p.Prime] {x : ℚ} (hx : x ∈ Zp p) :
    0 ≤ padicValRat p x := by
  by_cases h0 : x = 0
  · simp [h0]
  · rw [mem_Zp, padicNorm.eq_zpow_of_nonzero h0] at hx
    have hp1 : (1:ℚ) < p := by exact_mod_cast hp.out.one_lt
    have := (zpow_le_one_iff_right₀ hp1).mp hx
    omega


theorem main (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℚ)
    (hP : ∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) :
    (Even k → 4 ≤ k → P.coeff 1 = alphaK k ∧ P.coeff 2 = betaK k) ∧
      (∀ p : ℕ, p.Prime → k + 2 ≤ p → ∀ j : ℕ, 0 ≤ padicValRat p (P.coeff j)) := by
  have hPQ := P_eq_Q k P hP
  constructor
  · intro hev h4
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hodd : Odd k' := by
      rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
    constructor
    · rw [hPQ, Q_coeff_one, hodd.neg_one_pow, alphaK]
      push_cast; ring
    · rw [hPQ, Q_coeff_two k' hodd (by omega), beta_eq k' (by omega)]
  · intro p hp hkp j
    haveI : Fact p.Prime := ⟨hp⟩
    have hl := Q_lifts (p := p) k hkp
    rw [lifts_iff_coeff_lifts] at hl
    obtain ⟨⟨x, hx⟩, hxe⟩ := hl j
    rw [hPQ, ← hxe]
    exact padicValRat_nonneg_of_mem hx

end Gambini2026

theorem solution (k : ℕ) (hk : 1 ≤ k) (P : Polynomial ℚ)
    (hP : ∀ N : ℕ, k < N → P.eval (N : ℚ) = Nat.stirlingFirst N (N - k)) :
    (Even k → 4 ≤ k → P.coeff 1 = Gambini2026.alphaK k ∧ P.coeff 2 = Gambini2026.betaK k) ∧
      (∀ p : ℕ, p.Prime → k + 2 ≤ p → ∀ j : ℕ, 0 ≤ padicValRat p (P.coeff j)) :=
  Gambini2026.main k hk P hP
