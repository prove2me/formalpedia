-- Prove2me | solution 1 for PunctSketch.products_distinct
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T17:05:20.028822+00:00
-- url     : https://prove2.me/submissions/ab7c4c5c-e034-4f11-ae35-526ee31e1309

import Mathlib
import Definitions.hex_92.hex_4d.Def_PunctSketch_alpha

namespace PunctSketchProductsAux

open Nat

lemma lcmUpto_le_pow (m : ℕ) (hm : m ≠ 0) : lcmUpto m ≤ m ^ primeCounting m := by
  rw [lcmUpto_eq_prod_pow_log, ← primesLE_card_eq_primeCounting]
  exact Finset.prod_le_pow_card _ _ _ fun p _ => pow_log_le_self p hm

/-- `2^(p_k - 1) ≤ p_k^(k+1)`, from `2^m ≤ (m+1) lcm(1..m)` at `m = p_k - 1`. -/
lemma two_pow_le (k : ℕ) : 2 ^ (nth Nat.Prime k - 1) ≤ (nth Nat.Prime k) ^ (k + 1) := by
  set p := nth Nat.Prime k with hpdef
  have hp2 : 2 ≤ p := (prime_nth_prime k).two_le
  have hpi : primeCounting (p - 1) = k := by
    rw [primeCounting_sub_one]; exact primeCounting'_nth_eq k
  have h1 := Chebyshev.two_pow_le_mul_lcmUpto (p - 1)
  have h2 := lcmUpto_le_pow (p - 1) (by omega)
  rw [hpi] at h2
  rw [show p - 1 + 1 = p by omega] at h1
  calc 2 ^ (p - 1) ≤ p * lcmUpto (p - 1) := h1
    _ ≤ p * (p - 1) ^ k := Nat.mul_le_mul_left _ h2
    _ ≤ p * p ^ k := by gcongr; omega
    _ = p ^ (k + 1) := by ring

lemma cube_le (c : ℕ) (hc : 12 ≤ c) : c ^ 3 + 3 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have : 2 ^ (c + 1 - 1) = 2 * 2 ^ (c - 1) := by
      rw [show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ]; ring
    rw [this]; nlinarith [Nat.mul_le_mul_left (c * c) hc]

lemma large (k : ℕ) (hk : 125 ≤ k) : (nth Nat.Prime k) ^ 2 ≤ (k + 1) ^ 3 := by
  by_contra hlt
  push Not at hlt
  set p := nth Nat.Prime k with hpdef
  have hbig : 1415 ≤ p := by
    by_contra h
    push Not at h
    have h1 : 126 ^ 3 ≤ (k + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h2 : p ^ 2 ≤ 1414 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  set c := Nat.log 2 p + 1 with hcdef
  have hpc : p < 2 ^ c := Nat.lt_pow_succ_log_self (by norm_num) p
  have hcp : 2 ^ (c - 1) ≤ p := by
    rw [show c - 1 = Nat.log 2 p by omega]; exact Nat.pow_log_le_self 2 (by omega)
  have h' : 2 ^ (p - 1) < 2 ^ (c * (k + 1)) :=
    lt_of_le_of_lt (two_pow_le k) (by rw [pow_mul]; exact Nat.pow_lt_pow_left hpc (by omega))
  have hlin : p - 1 < c * (k + 1) := (Nat.pow_lt_pow_iff_right (by norm_num)).mp h'
  have hc3 : c ^ 3 + 3 ≤ p := by
    by_cases hc : 12 ≤ c
    · exact (cube_le c hc).trans hcp
    · have : c ^ 3 ≤ 11 ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
  clear_value c p
  obtain ⟨x, rfl⟩ : ∃ x, p = x + 3 := ⟨p - 3, by omega⟩
  have hq : (x + 2) ^ 3 < (c * (k + 1)) ^ 3 :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have hc0 : 0 < c := by omega
  have e1 : (c * (k + 1)) ^ 3 = c ^ 3 * (k + 1) ^ 3 := by ring
  have e2 : c ^ 3 * (k + 1) ^ 3 ≤ c ^ 3 * (x + 3) ^ 2 := Nat.mul_le_mul_left _ hlt.le
  have e3 : c ^ 3 * (x + 3) ^ 2 ≤ x * (x + 3) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  nlinarith

def primeList : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,
  97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,
  227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,
  367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,
  509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,
  661,673,677,683,691]

def isPrimeB (p : ℕ) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

lemma isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  refine Nat.prime_def_lt.mpr ⟨h.1, fun m hm hdvd => ?_⟩
  rcases h.2 m hm with h2 | h2
  · interval_cases m
    · exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (by omega)
    · rfl
  · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) h2

lemma chain_ok : ((List.range 124).all fun k =>
    decide (primeList[k]! < primeList[k + 1]!) && isPrimeB primeList[k + 1]!) = true := by
  decide +kernel

lemma list_bound : ((List.range 125).all fun k =>
    decide (k < 2) || decide (primeList[k]! ^ 2 ≤ (k + 1) ^ 3)) = true := by
  decide +kernel

lemma nth_succ_le {k q : ℕ} (hq : q.Prime) (h : nth Nat.Prime k < q) :
    nth Nat.Prime (k + 1) ≤ q := by
  have h1 : count Nat.Prime (nth Nat.Prime k + 1) = k + 1 :=
    count_nth_succ_of_infinite infinite_setOfPred_prime k
  have h2 : count Nat.Prime (nth Nat.Prime k + 1) ≤ count Nat.Prime q := count_monotone _ h
  have h3 : count Nat.Prime (q + 1) = count Nat.Prime q + 1 := by simp [count_succ, hq]
  exact Nat.le_of_lt_succ (nth_lt_of_lt_count (n := q + 1) (by omega))

lemma small_nth (k : ℕ) (hk : k < 125) : nth Nat.Prime k ≤ primeList[k]! := by
  induction k with
  | zero => rw [nth_prime_zero_eq_two]; decide
  | succ k ih =>
    have hc := List.all_eq_true.mp chain_ok k (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact nth_succ_le (isPrimeB_sound hc.2) (lt_of_le_of_lt (ih (by omega)) hc.1)

lemma small (k : ℕ) (hk2 : 2 ≤ k) (hk : k < 125) : (nth Nat.Prime k) ^ 2 ≤ (k + 1) ^ 3 := by
  have hb := List.all_eq_true.mp list_bound k (List.mem_range.mpr hk)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hb
  rcases hb with hb | hb
  · omega
  · exact (Nat.pow_le_pow_left (small_nth k hk) 2).trans hb

lemma sq_bound (k : ℕ) (hk2 : 2 ≤ k) : (nth Nat.Prime k) ^ 2 ≤ (k + 1) ^ 3 := by
  rcases lt_or_ge k 125 with h | h
  · exact small k hk2 h
  · exact large k h

lemma prod_bound {i j : ℕ} (hij : i < j) : nth Nat.Prime i * nth Nat.Prime j ≤ (j + 1) ^ 3 := by
  have hmono := nth_strictMono infinite_setOfPred_prime hij
  rcases lt_or_ge j 2 with hj | hj
  · obtain rfl : j = 1 := by omega
    obtain rfl : i = 0 := by omega
    rw [nth_prime_zero_eq_two, nth_prime_one_eq_three]; norm_num
  · calc nth Nat.Prime i * nth Nat.Prime j ≤ nth Nat.Prime j * nth Nat.Prime j :=
          Nat.mul_le_mul_right _ hmono.le
      _ = (nth Nat.Prime j) ^ 2 := by ring
      _ ≤ (j + 1) ^ 3 := sq_bound j hj

lemma prod_lt {n Q i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) (hQ : n ^ 3 < Q) :
    nth Nat.Prime i * nth Nat.Prime j < Q := by
  rcases lt_or_gt_of_ne hij with h | h
  · have := prod_bound h
    have : (j + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hj 3
    omega
  · have := prod_bound h
    have : (i + 1) ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hi 3
    rw [mul_comm]; omega

end PunctSketchProductsAux

open PunctSketch PunctSketchProductsAux in
theorem solution {n Q : ℕ} [Fact Q.Prime] (hn : 2 ≤ n) (hQ : n ^ 3 < Q) (i j i' j' : Fin n)
    (hij : i ≠ j) (hij' : i' ≠ j') (h : alpha Q i * alpha Q j = alpha Q i' * alpha Q j') :
    s(i, j) = s(i', j') := by
  have hinj := Nat.nth_injective Nat.infinite_setOfPred_prime
  have hne : (i : ℕ) ≠ j := fun e => hij (Fin.ext e)
  have hne' : (i' : ℕ) ≠ j' := fun e => hij' (Fin.ext e)
  simp only [alpha, ← Nat.cast_mul] at h
  have h1 := prod_lt i.isLt j.isLt hne hQ
  have h2 := prod_lt i'.isLt j'.isLt hne' hQ
  have heq : Nat.nth Nat.Prime i * Nat.nth Nat.Prime j =
      Nat.nth Nat.Prime i' * Nat.nth Nat.Prime j' := by
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
  have hpi := Nat.prime_nth_prime (i : ℕ)
  have hpj := Nat.prime_nth_prime (j : ℕ)
  have hpi' := Nat.prime_nth_prime (i' : ℕ)
  have hpj' := Nat.prime_nth_prime (j' : ℕ)
  have hd : Nat.nth Nat.Prime i ∣ Nat.nth Nat.Prime i' * Nat.nth Nat.Prime j' :=
    heq ▸ dvd_mul_right _ _
  rcases (Nat.Prime.dvd_mul hpi).mp hd with hd | hd
  · have e1 := (Nat.prime_dvd_prime_iff_eq hpi hpi').mp hd
    rw [e1] at heq
    have e2 := Nat.eq_of_mul_eq_mul_left hpi'.pos heq
    rw [Fin.ext (hinj e1), Fin.ext (hinj e2)]
  · have e1 := (Nat.prime_dvd_prime_iff_eq hpi hpj').mp hd
    rw [e1, mul_comm (Nat.nth Nat.Prime i')] at heq
    have e2 := Nat.eq_of_mul_eq_mul_left hpj'.pos heq
    rw [Fin.ext (hinj e1), Fin.ext (hinj e2)]
    exact Sym2.eq_swap
