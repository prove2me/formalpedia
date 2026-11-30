-- Prove2me | solution 1 for LL_Decomp1528c.theta_ge_half_small
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T17:56:27.56337+00:00
-- url     : https://prove2.me/submissions/417924ee-11e3-492b-ae2d-d8fb5d95aacf

import Mathlib

open Real Finset Chebyshev

namespace Sol_LL_Decomp1528c

/-- The primes up to 920. -/
def thetaSmallList : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919]

lemma thetaSmallList_nodup : thetaSmallList.Nodup := by decide +kernel

lemma thetaSmallList_prime : ∀ p ∈ thetaSmallList, p.Prime := by
  have h : thetaSmallList.Forall Nat.Prime := by
    simp only [thetaSmallList, List.forall_cons, List.Forall]
    norm_num
  exact List.forall_iff_forall_mem.1 h

lemma thetaSmall_lb (a b : ℕ) (l : List ℕ) (hnd : l.Nodup) (hpr : ∀ p ∈ l, p.Prime)
    (hle : ∀ p ∈ l, p ≤ a) (hN : 3 ^ b ≤ l.prod ^ 2) : (b : ℝ) / 2 ≤ θ (a : ℝ) := by
  rw [theta_eq_log_primorial, Nat.floor_natCast]
  have hsub : l.toFinset ⊆ (Finset.range (a + 1)).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by have := hle p hp; omega, hpr p hp⟩
  have hlp : (∏ p ∈ l.toFinset, p) = l.prod := by
    rw [List.prod_toFinset _ hnd]; simp
  have hprod : l.prod ≤ primorial a := by
    rw [← hlp]
    unfold primorial
    exact Finset.prod_le_prod_of_subset_of_one_le' hsub
      (fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le)
  have h3 : ((3 : ℕ) : ℝ) ^ b ≤ ((primorial a : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast hN.trans (Nat.pow_le_pow_left hprod 2)
  have hpos : (0 : ℝ) < (primorial a : ℕ) := by exact_mod_cast primorial_pos a
  have hl := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at hl
  have hlog3 : 1 ≤ Real.log 3 := by
    have h := Real.exp_one_lt_d9
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogp : 0 ≤ Real.log ((primorial a : ℕ) : ℝ) := Real.log_nonneg (by
    have : 1 ≤ primorial a := primorial_pos a
    exact_mod_cast this)
  push_cast at hl
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  nlinarith

lemma thetaSmall_cert_11 : ((14 : ℕ) : ℝ) / 2 ≤ θ ((11 : ℕ) : ℝ) :=
  thetaSmall_lb 11 14 (thetaSmallList.filter (· ≤ 11)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_14 : ((18 : ℕ) : ℝ) / 2 ≤ θ ((14 : ℕ) : ℝ) :=
  thetaSmall_lb 14 18 (thetaSmallList.filter (· ≤ 14)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_18 : ((23 : ℕ) : ℝ) / 2 ≤ θ ((18 : ℕ) : ℝ) :=
  thetaSmall_lb 18 23 (thetaSmallList.filter (· ≤ 18)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_23 : ((34 : ℕ) : ℝ) / 2 ≤ θ ((23 : ℕ) : ℝ) :=
  thetaSmall_lb 23 34 (thetaSmallList.filter (· ≤ 23)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_34 : ((47 : ℕ) : ℝ) / 2 ≤ θ ((34 : ℕ) : ℝ) :=
  thetaSmall_lb 34 47 (thetaSmallList.filter (· ≤ 34)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_47 : ((74 : ℕ) : ℝ) / 2 ≤ θ ((47 : ℕ) : ℝ) :=
  thetaSmall_lb 47 74 (thetaSmallList.filter (· ≤ 47)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_74 : ((119 : ℕ) : ℝ) / 2 ≤ θ ((74 : ℕ) : ℝ) :=
  thetaSmall_lb 74 119 (thetaSmallList.filter (· ≤ 74)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_119 : ((194 : ℕ) : ℝ) / 2 ≤ θ ((119 : ℕ) : ℝ) :=
  thetaSmall_lb 119 194 (thetaSmallList.filter (· ≤ 119)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_194 : ((324 : ℕ) : ℝ) / 2 ≤ θ ((194 : ℕ) : ℝ) :=
  thetaSmall_lb 194 324 (thetaSmallList.filter (· ≤ 194)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_324 : ((546 : ℕ) : ℝ) / 2 ≤ θ ((324 : ℕ) : ℝ) :=
  thetaSmall_lb 324 546 (thetaSmallList.filter (· ≤ 324)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_546 : ((920 : ℕ) : ℝ) / 2 ≤ θ ((546 : ℕ) : ℝ) :=
  thetaSmall_lb 546 920 (thetaSmallList.filter (· ≤ 546)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)
lemma thetaSmall_cert_920 : ((1000 : ℕ) : ℝ) / 2 ≤ θ ((920 : ℕ) : ℝ) :=
  thetaSmall_lb 920 1000 (thetaSmallList.filter (· ≤ 920)) (thetaSmallList_nodup.filter _)
    (fun p hp => thetaSmallList_prime p (List.mem_filter.1 hp).1)
    (fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2) (by decide +kernel)

theorem theta_ge_half_small (n : ℕ) (h1 : 11 ≤ n) (h2 : n < 1000) : ((n : ℝ) + 1) / 2 ≤ θ n := by
  have step : ∀ a b : ℕ, a ≤ n → n < b → ((b : ℕ) : ℝ) / 2 ≤ θ ((a : ℕ) : ℝ) →
      ((n : ℝ) + 1) / 2 ≤ θ n := by
    intro a b ha hb hθ
    have hb' : ((n : ℝ) + 1) ≤ b := by exact_mod_cast hb
    have hm : θ (a : ℝ) ≤ θ (n : ℝ) := theta_mono (by exact_mod_cast ha)
    linarith
  rcases lt_or_ge n 14 with h14 | h14
  · exact step 11 14 (by omega) h14 thetaSmall_cert_11
  rcases lt_or_ge n 18 with h18 | h18
  · exact step 14 18 (by omega) h18 thetaSmall_cert_14
  rcases lt_or_ge n 23 with h23 | h23
  · exact step 18 23 (by omega) h23 thetaSmall_cert_18
  rcases lt_or_ge n 34 with h34 | h34
  · exact step 23 34 (by omega) h34 thetaSmall_cert_23
  rcases lt_or_ge n 47 with h47 | h47
  · exact step 34 47 (by omega) h47 thetaSmall_cert_34
  rcases lt_or_ge n 74 with h74 | h74
  · exact step 47 74 (by omega) h74 thetaSmall_cert_47
  rcases lt_or_ge n 119 with h119 | h119
  · exact step 74 119 (by omega) h119 thetaSmall_cert_74
  rcases lt_or_ge n 194 with h194 | h194
  · exact step 119 194 (by omega) h194 thetaSmall_cert_119
  rcases lt_or_ge n 324 with h324 | h324
  · exact step 194 324 (by omega) h324 thetaSmall_cert_194
  rcases lt_or_ge n 546 with h546 | h546
  · exact step 324 546 (by omega) h546 thetaSmall_cert_324
  rcases lt_or_ge n 920 with h920 | h920
  · exact step 546 920 (by omega) h920 thetaSmall_cert_546
  exact step 920 1000 (by omega) h2 thetaSmall_cert_920

end Sol_LL_Decomp1528c

theorem solution (n : ℕ) (h1 : 11 ≤ n) (h2 : n < 1000) : ((n : ℝ) + 1) / 2 ≤ θ n := Sol_LL_Decomp1528c.theta_ge_half_small n h1 h2
