-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a373308
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:58:14.633823+00:00
-- url     : https://prove2.me/submissions/75ec394f-e788-4a63-a26b-5f0cd31f934e

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic
import Definitions.hex_f0.hex_37.Def_Sublemma_Rem_oeis_a373308

set_option autoImplicit false

open Problem
open Polynomial

namespace T
open Problem Polynomial

lemma cf (f : ℤ[X]) (j n : ℕ) : (f * (1 - X ^ j) ^ 3).coeff n = f.coeff n -
    3 * (if j ≤ n then f.coeff (n-j) else 0) + 3 * (if j*2 ≤ n then f.coeff (n-j*2) else 0) -
    (if j*3 ≤ n then f.coeff (n-j*3) else 0) := by
  rw [show f * (1-X^j)^3 = f - C 3 * (f*X^j) + C 3 * (f*X^(j*2)) - f*X^(j*3) by
    simp only [map_ofNat, pow_mul]; ring]
  simp [coeff_mul_X_pow']

lemma ts (d n : ℕ) (hd : n < d) : (truncation d).coeff n = a n := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have : d < 2 ^ d := Nat.lt_two_pow_self
    rw [truncation, Finset.prod_range_succ, cf]
    simpa [truncation, show ¬2^d ≤ n by omega, show ¬2^d*2 ≤ n by omega, show ¬2^d*3 ≤ n by omega] using ih

lemma sc (n : ℕ) : a n = (expand ℤ 2 (truncation (n+1)) * (1-X^1)^3).coeff n := by
  rw [← ts (n+2) n (by omega), truncation, Finset.prod_range_succ', truncation, map_prod]
  simp only [map_pow, map_sub, map_one, expand_X, pow_one, pow_zero]
  refine congrArg (fun p : ℤ[X] => (p * (1 - X) ^ 3).coeff n) (Finset.prod_congr rfl fun j _ => ?_)
  rw [← pow_mul, pow_succ' 2 j]

lemma first : a 0 = 1 ∧ a 1 = -3 := by
  have h0 : a 0 = (1 * (1-X^1)^3 : ℤ[X]).coeff 0 := by simp [a, truncation]
  have h1 : a 1 = ((1 * (1-X^1)^3) * (1-X^2)^3 : ℤ[X]).coeff 1 := by
    simp [a, truncation, Finset.prod_range_succ]
  rw [h0, h1]; simp only [cf]; norm_num [coeff_one]

lemma ev (n : ℕ) : a (2*n+2) = a (n+1) + 3 * a n := by
  rw [sc, cf]; simp only [one_mul, coeff_expand (by decide : 0 < 2)]
  split_ifs <;> try omega
  all_goals simp only [show (2*n+2)/2=n+1 by omega, show (2*n+2-2)/2=n by omega, sub_zero, mul_zero]
  all_goals rw [ts _ _ (by omega), ts _ _ (by omega)]

lemma od (n : ℕ) : a (2*n+3) = -(3*a (n+1)) - a n := by
  rw [sc, cf]; simp only [one_mul, coeff_expand (by decide : 0 < 2)]
  split_ifs <;> try omega
  all_goals simp only [show (2*n+3-1)/2=n+1 by omega, show (2*n+3-3)/2=n by omega, zero_sub, mul_zero, add_zero]
  all_goals rw [ts _ _ (by omega), ts _ _ (by omega)]

lemma pa (n : ℕ) : a n % 2 = if n%4 ≤ 1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · norm_num [first.1]
    · norm_num [first.2]
    have := ih (n/2) (by omega)
    have := ih (n/2+1) (by omega)
    rcases (by omega : n+1+1=2*(n/2)+2 ∨ n+1+1=2*(n/2)+3) with h|h <;> rw [h]
    · rw [ev]; split_ifs at * <;> omega
    · rw [od]; split_ifs at * <;> omega

lemma gd (b : ℕ) : (∀ t ∈ Nat.digits 4 b, t ≤ 1) ↔ b%4 ≤ 1 ∧ ∀ t ∈ Nat.digits 4 (b/4), t ≤ 1 := by
  rcases eq_or_ne b 0 with rfl|h
  · simp
  rw [Nat.digits_eq_cons_digits_div (by decide) h]; simp

lemma zs (m : ℕ) : zeroIndex m ↔ (m%4=0 ∨ m%4=3) ∧ zeroIndex (m/4) := by
  unfold zeroIndex
  constructor
  · rintro ⟨b, rfl, hg⟩
    obtain ⟨hb, h⟩ := (gd b).1 hg
    rcases (by omega : b%4=0 ∨ b%4=1) with hb|hb <;> exact ⟨by omega, b/4, by omega, h⟩
  · rintro ⟨hm, b, h, hg⟩
    refine ⟨4*b + m%4/3, by omega, (gd _).2 ⟨by omega, ?_⟩⟩
    rwa [show (4*b + m%4/3)/4=b by omega]

lemma f3 (n : ℕ) : a (4*n+3) = 8*a n := by
  cases n with
  | zero => rw [show 4*0+3=2*0+3 by rfl, od, first.1, first.2]; norm_num
  | succ n => rw [show 4*(n+1)+3=2*(2*n+2)+3 by omega, od, show 2*n+2+1=2*n+3 by omega, od, ev]; ring

lemma f6 (n : ℕ) : a (4*n+6) = 8*a n := by
  rw [show 4*n+6=2*(2*n+2)+2 by omega, ev, show 2*n+2+1=2*n+3 by omega, od, ev]; ring

lemma cl (n : ℕ) : a n=0 ↔ zeroIndex (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n%4 ≤ 1
    · have := pa n; rw [if_pos h] at this; rw [zs]; constructor <;> intro <;> omega
    by_cases h2 : n=2
    · subst h2; have := ev 0; rw [first.1, first.2] at this; norm_num at this
      exact ⟨fun _ => ⟨1, rfl, by decide⟩, fun _ => this⟩
    obtain ⟨k, rfl|rfl⟩ : ∃ k, n=4*k+6 ∨ n=4*k+3 := ⟨(n-3)/4, by omega⟩
    · rw [f6, zs, show (4*k+6+1)/4=k+1 by omega, ← ih k (by omega)]; simp [show (4*k+6+1)%4=3 by omega]
    · rw [f3, zs, show (4*k+3+1)/4=k+1 by omega, ← ih k (by omega)]; simp [show (4*k+3+1)%4=0 by omega]

lemma te (k : ℕ) : thue (2*k) = thue k := by
  rcases eq_or_ne k 0 with rfl|hk
  · simp
  unfold thue; rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]; simp

lemma tod (k : ℕ) : thue (2*k+1) = -thue k := by
  unfold thue; rw [Nat.digits_eq_cons_digits_div (by decide) (by omega)]
  simp [show (2*k+1)%2=1 by omega, show (2*k+1)/2=k by omega, pow_add]

lemma rs (n : ℕ) : (3:ℤ) ∣ (if 3 ∣ n then thue (n/3) else 0) - a n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|_|n
    · norm_num [first.1, thue]
    · norm_num [first.2]
    have h1 := ih (n/2) (by omega)
    have h2 := ih (n/2+1) (by omega)
    rcases (by omega : n+1+1=2*(n/2)+2 ∨ n+1+1=2*(n/2)+3) with h|h <;> rw [h]
    · rw [ev]; by_cases hd : 3 ∣ n/2+1
      · rw [if_pos hd] at h2; rw [if_pos (by omega), show (2*(n/2)+2)/3=2*((n/2+1)/3) by omega, te]; omega
      · rw [if_neg hd] at h2; rw [if_neg (by omega)]; omega
    · rw [od]; by_cases hd : 3 ∣ n/2
      · rw [if_pos hd] at h1; rw [if_pos (by omega), show (2*(n/2)+3)/3=2*(n/2/3)+1 by omega, tod]; omega
      · rw [if_neg hd] at h1; rw [if_neg (by omega)]; omega

end T
open Problem T

theorem solution : (∀ n : ℕ, a (3*n) ≡ thue n [ZMOD 3] ∧ 3 ∣ a (3*n+1) ∧ 3 ∣ a (3*n+2)) ∧
    (∀ n : ℕ, a n = 0 ↔ zeroIndex (n+1)) := by
  refine ⟨fun n => ?_, cl⟩
  have h := rs (3*n); have h1 := rs (3*n+1); have h2 := rs (3*n+2)
  rw [if_pos (by omega), show 3*n/3=n by omega] at h
  rw [if_neg (by omega)] at h1 h2
  exact ⟨Int.modEq_iff_dvd.2 h, by omega, by omega⟩
