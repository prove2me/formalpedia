-- Prove2me | solution 1 for WilsonFactorials.hyper_wilson_mod_cube
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:17:07.489268+00:00
-- url     : https://prove2.me/submissions/5f908f84-e52b-4b08-afe5-993921679067

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

open Finset
namespace HyperWilson

/-- The hyperfactorial, including the empty product H(0) = 1. -/
def H (n : ℕ) : ℕ := ∏ k ∈ Ico 1 (n + 1), k ^ k

section Algebra
variable {R : Type*} [CommRing R]

/-- Using an even exponent avoids division by 2 in the quadratic term. -/
private lemma even_pow (x : R) (hx : x ^ 3 = 0) (n : ℕ) :
    ((1 - x) ^ n) ^ 2 = 1 - 2 * n * x + n * (2 * (n : R) - 1) * x ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (1 - x) n, mul_pow, ih, Nat.cast_succ]
    have h4 : x ^ 4 = 0 := by rw [pow_succ, hx, zero_mul]
    ring_nf
    simp only [hx, h4, mul_zero, zero_mul]
    ring

private def D (t u : R) : R := 1 - 2 * t + (2 - u) * t ^ 2

/-- The coefficient of t² in the product has a single sum of reciprocals. -/
private lemma prod_D (t : R) (ht : t ^ 3 = 0) (u : ℕ → R) (s : Finset ℕ) :
    (∏ k ∈ s, D t (u k)) =
      1 - 2 * s.card * t + (2 * (s.card : R) ^ 2 - ∑ k ∈ s, u k) * t ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [prod_insert hk, ih, card_insert_of_notMem hk, Nat.cast_succ, sum_insert hk]
    unfold D
    have h4 : t ^ 4 = 0 := by rw [pow_succ, ht, zero_mul]
    ring_nf
    simp only [ht, h4, zero_mul, add_zero]
    ring

private lemma local_shift {t : R} (ht : t ^ 3 = 0) (k : ℕ) (u : R)
    (hu : (k : R) * u = 1) :
    ((k : R) ^ k) ^ 2 * D t u = ((t - (k : R)) ^ k) ^ 2 := by
  have he : t - (k : R) = -((k : R) * (1 - t * u)) := by
    linear_combination -t * hu
  have hx : (t * u) ^ 3 = 0 := by rw [mul_pow, ht, zero_mul]
  rw [he, pow_right_comm (-_) k 2, neg_sq, pow_right_comm _ 2 k, mul_pow, mul_pow,
    even_pow _ hx]
  congr 1
  unfold D
  linear_combination (2 * t - (2 * k * u + 2 - u) * t ^ 2) * hu

end Algebra

private abbrev A (p : ℕ) := ZMod (p ^ 3)

private lemma cube (p : ℕ) : (p : A p) ^ 3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma inv_ok {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (k : A p) * (k : A p)⁻¹ = 1 := by
  obtain ⟨hl, hu⟩ := mem_Ico.mp hk
  apply ZMod.coe_mul_inv_eq_one
  exact (hp.coprime_iff_not_dvd.mpr (fun h => hu.not_ge (Nat.le_of_dvd hl h))).symm.pow_right 3

/-- The reflected reciprocal terms cancel after multiplication by p². -/
private lemma reciprocal_sum {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    (∑ k ∈ Ico 1 p, (k : A p)⁻¹) * (p : A p) ^ 2 = 0 := by
  let f (k : ℕ) := (k : A p)⁻¹ * (p : A p) ^ 2
  have hrev : (∑ k ∈ Ico 1 p, f (p - k)) = ∑ k ∈ Ico 1 p, f k := by
    simpa using sum_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)
  have hc : (2 : A p) * (∑ k ∈ Ico 1 p, f k) = 0 := by
    rw [two_mul]
    nth_rw 1 [← hrev]
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro k hk
    have hj : p - k ∈ Ico 1 p := by
      rw [mem_Ico] at hk ⊢
      omega
    let a := (k : A p)⁻¹
    let b := ((↑(p - k) : A p))⁻¹
    have h1 : (k : A p) * a = 1 := inv_ok hp hk
    have h2 : ((p : A p) - k) * b = 1 := by
      rw [← Nat.cast_sub (mem_Ico.mp hk).2.le]
      exact inv_ok hp hj
    change b * (p : A p) ^ 2 + a * (p : A p) ^ 2 = 0
    linear_combination a * b * cube p - b * (p : A p) ^ 2 * h1 - a * (p : A p) ^ 2 * h2
  have htwo : (2 : A p) * (2 : A p)⁻¹ = 1 := by
    simpa only [Nat.cast_ofNat] using inv_ok hp (k := 2) (mem_Ico.mpr ⟨by decide, ho⟩)
  rw [sum_mul]
  change (∑ k ∈ Ico 1 p, f k) = 0
  rw [← one_mul (∑ k ∈ Ico 1 p, f k), ← htwo, mul_comm (2 : A p), mul_assoc, hc, mul_zero]

private lemma correction {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    (∏ k ∈ Ico 1 p, D (p : A p) (k : A p)⁻¹) = 1 + 2 * (p : A p) := by
  rw [prod_D _ (cube p), Nat.card_Ico, Nat.cast_sub hp.one_le, Nat.cast_one,
    sub_mul, reciprocal_sum hp ho]
  linear_combination (2 * (p : A p) - 4) * cube p

private lemma reflect_prod {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R) :
    (∏ k ∈ Ico 1 p, f (p - k)) = ∏ k ∈ Ico 1 p, f k := by
  simpa using prod_Ico_reflect f 1 (m := p) (n := p) (Nat.le_succ p)

private lemma pair {p k : ℕ} (hp : p.Prime) (hk : k ∈ Ico 1 p) :
    (((k : A p) ^ k) ^ 2 * D (p : A p) (k : A p)⁻¹) *
      (((↑(p - k) : A p) ^ (p - k)) ^ 2) = ((↑(p - k) : A p) ^ p) ^ 2 := by
  have h := (mem_Ico.mp hk).2.le
  rw [local_shift (cube p) k _ (inv_ok hp hk), ← Nat.cast_sub h, ← mul_pow,
    ← pow_add, Nat.add_sub_of_le h]

/-- Reflection converts the corrected hyperfactorial into an ordinary factorial. -/
theorem reflection {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    (1 + 2 * (p : ZMod (p ^ 3))) * (H (p - 1) : ZMod (p ^ 3)) ^ 4 =
      (((p - 1).factorial : ZMod (p ^ 3)) ^ p) ^ 2 := by
  have h := prod_congr (s₁ := Ico 1 p) rfl (fun k hk => pair hp hk)
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow, correction hp ho,
    prod_pow, reflect_prod p (fun k => (k : A p) ^ k), prod_pow, prod_pow,
    reflect_prod p (fun k => (k : A p))] at h
  unfold H
  rw [← prod_Ico_id_eq_factorial, Nat.sub_add_cancel hp.one_le, prod_natCast, prod_natCast]
  simp only [Nat.cast_pow]
  exact Eq.trans (by ring) h

/-- The first nonconstant term records the Wilson quotient q. -/
theorem quotient_formula {p q : ℕ} (hp : p.Prime) (ho : 2 < p)
    (hq : (p - 1).factorial + 1 = p * q) :
    (1 + 2 * (p : ZMod (p ^ 3))) * (H (p - 1) : ZMod (p ^ 3)) ^ 4 =
      1 - (p : ZMod (p ^ 3)) ^ 2 * (2 * (q : ZMod (p ^ 3))) := by
  have hf : ((p - 1).factorial : A p) = -(1 - (p : A p) * q) := by
    have hc := congrArg (fun n : ℕ => (n : A p)) hq
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hc
    rw [← hc]
    ring
  have hx : ((p : A p) * q) ^ 3 = 0 := by rw [mul_pow, cube, zero_mul]
  rw [reflection hp ho, hf, pow_right_comm _ p 2, neg_sq, pow_right_comm _ 2 p,
    even_pow _ hx]
  linear_combination ((2 * (p : A p) - 1) * (q : A p) ^ 2) * cube p

/-- Theorem 2. A prime greater than two is a Wilson prime exactly when the
corrected fourth power of the hyperfactorial is one modulo p³. -/
theorem wilson_iff_hyperfactorial {p : ℕ} (hp : p.Prime) (ho : 2 < p) :
    p ^ 2 ∣ (p - 1).factorial + 1 ↔
      (1 + 2 * p) * H (p - 1) ^ 4 ≡ 1 [MOD p ^ 3] := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma,
      neg_add_cancel]
  obtain ⟨q, hq⟩ := hd
  have hleft : p ^ 2 ∣ (p - 1).factorial + 1 ↔ p ∣ q := by
    rw [hq, sq, Nat.mul_dvd_mul_iff_left hp.pos]
  have hright : p ^ 3 ∣ p ^ 2 * (2 * q) ↔ p ∣ q := by
    have h2 : ¬ p ∣ 2 := fun h => ho.not_ge (Nat.le_of_dvd (by decide) h)
    rw [pow_succ p 2, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos 2), hp.dvd_mul,
      or_iff_right h2]
  rw [hleft, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [quotient_formula hp ho hq, sub_eq_self, ← hright, ← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

end HyperWilson

theorem solution (p : ℕ) (hp : p.Prime) (ho : 2 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    ((1 + 2 * (p : ℤ)) * (H : ℤ)^4 ≡ 1 - 2 * (p : ℤ)^2 * W [ZMOD (p : ℤ)^3]) ∧
    (p^2 ∣ (p - 1).factorial + 1 ↔ (1 + 2*p) * H^4 ≡ 1 [MOD p^3]) := by
  let : Fact p.Prime := ⟨hp⟩
  have hd : p ∣ (p - 1).factorial + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, ZMod.wilsons_lemma,
      neg_add_cancel]
  have he : WilsonFactorials.hyperFactorial (p - 1) = HyperWilson.H (p - 1) := by
    simp only [HyperWilson.H, Ico_add_one_right_eq_Icc, WilsonFactorials.hyperFactorial]
  dsimp only
  rw [he]
  refine ⟨?_, HyperWilson.wilson_iff_hyperfactorial hp ho⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_one, Int.cast_ofNat]
  rw [HyperWilson.quotient_formula hp ho (Nat.mul_div_cancel' hd).symm]
  ring
