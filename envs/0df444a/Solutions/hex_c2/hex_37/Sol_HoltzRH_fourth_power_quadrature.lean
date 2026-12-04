-- Prove2me | solution 1 for HoltzRH.fourth_power_quadrature
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-04T19:25:48.510598+00:00
-- url     : https://prove2.me/submissions/eb8ca754-7490-4610-ae37-99b26b99ad6d

import Definitions.hex_bb.hex_cc.Def_HoltzRH
import Mathlib

/-!
# Lemma 2.1 (fourth-power quadrature) of O. Holtz, "The Riemann Hypothesis for humans",
arXiv:2612.03144.

Write `f_s(t) = 4 t^{3-4s} R_d(t⁴)`. The substitution `y = t⁴` turns `∫_1^∞ R_d(y) y^{-s} dy`
into `∫_1^∞ f_s`, and the series is `∑_{j ≥ 1} f_s(j)`. With the trapezoid errors
`E_j(s) = ∫_j^{j+1} f_s − (f_s(j) + f_s(j+1))/2` we get, for `Re s > 1`,
`∫_1^∞ R_d(y) y^{-s} dy − ∑_j f_s(j) = ∑_j E_j(s) − 2 R_d(1)`.
Each `E_j` is entire (its integral is a Mellin transform of a compactly supported function), and
on `[j, j+1]` we split `R_d(t⁴) = S₀(j⁴) − c − S₁(j⁴)/t⁴ − log(t⁴)/φ(Q) + K(t)` with
`|K(t)| ≪ log j / j²` (only the primes in `(j⁴, (j+1)⁴]` contribute to `K`). The smooth part has
second derivative `≪ j^{1-4σ} log² j`, so `|E_j(s)| ≪ (1 + log j)² j^{1 − 4 Re s}` locally
uniformly in `s`; this is summable for `Re s > 1/2`, so `∑_j E_j` is holomorphic there.
-/

set_option maxHeartbeats 4000000

namespace HoltzRH.Quad

open Complex Set Filter MeasureTheory intervalIntegral

/-- Trapezoid rule on a unit interval: it is exact for affine functions, so its error is
controlled by a uniform bound on the deviation from an affine function. -/
lemma trap_bound {h : ℝ → ℂ} {x : ℝ} {D : ℂ} {M : ℝ}
    (hi : IntervalIntegrable h volume x (x + 1))
    (hb : ∀ t ∈ Icc x (x + 1), ‖h t - h x - ((t - x : ℝ) : ℂ) * D‖ ≤ M) :
    ‖(∫ t in x..x + 1, h t) - (h x + h (x + 1)) / 2‖ ≤ 2 * M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hb x ⟨le_rfl, by linarith⟩)
  set g : ℝ → ℂ := fun t => h t - h x - ((t - x : ℝ) : ℂ) * D with hg_def
  have hlin : IntervalIntegrable (fun t : ℝ => h x + ((t - x : ℝ) : ℂ) * D) volume x (x + 1) := by
    apply Continuous.intervalIntegrable; fun_prop
  have hg : IntervalIntegrable g volume x (x + 1) := by
    have e : g = fun t => h t - (h x + ((t - x : ℝ) : ℂ) * D) := by
      funext t; simp only [g]; ring
    rw [e]; exact hi.sub hlin
  have i1 : ∫ t in x..x + 1, h x = h x := by
    simp only [intervalIntegral.integral_const]; simp
  have i2 : ∫ t in x..x + 1, ((t - x : ℝ) : ℂ) * D = D / 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id intervalIntegrable_const]
    simp only [integral_id, intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have hlinint : ∫ t in x..x + 1, (h x + ((t - x : ℝ) : ℂ) * D) = h x + D / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      (by apply Continuous.intervalIntegrable; fun_prop), i1, i2]
  have hsplit : ∫ t in x..x + 1, h t = (∫ t in x..x + 1, g t) + (h x + D / 2) := by
    rw [← hlinint, ← intervalIntegral.integral_add hg hlin]
    congr 1; funext t; simp [g]
  have hgint : ‖∫ t in x..x + 1, g t‖ ≤ M := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := x + 1) (C := M)
      (f := g) (fun t ht => by
        rw [uIoc_of_le (by linarith)] at ht
        exact hb t ⟨ht.1.le, ht.2⟩)
    simpa using this
  have hg1 : ‖g (x + 1)‖ ≤ M := hb (x + 1) ⟨by linarith, le_rfl⟩
  have hE : (∫ t in x..x + 1, h t) - (h x + h (x + 1)) / 2 = (∫ t in x..x + 1, g t) - g (x + 1) / 2 := by
    rw [hsplit]; simp only [g]; push_cast; ring
  rw [hE]
  calc ‖(∫ t in x..x + 1, g t) - g (x + 1) / 2‖ ≤ ‖∫ t in x..x + 1, g t‖ + ‖g (x + 1)‖ / 2 := by
        refine (norm_sub_le _ _).trans ?_; simp
    _ ≤ M + M / 2 := by gcongr
    _ ≤ 2 * M := by linarith

/-- Second-order Taylor bound on a unit interval from a bound on the second derivative. -/
lemma taylor2 {h h' h'' : ℝ → ℂ} {x M : ℝ}
    (hd : ∀ t ∈ Icc x (x + 1), HasDerivAt h (h' t) t)
    (hd' : ∀ t ∈ Icc x (x + 1), HasDerivAt h' (h'' t) t)
    (hM : ∀ t ∈ Icc x (x + 1), ‖h'' t‖ ≤ M) :
    ∀ t ∈ Icc x (x + 1), ‖h t - h x - ((t - x : ℝ) : ℂ) * h' x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨le_rfl, by linarith⟩)
  have A : ∀ t ∈ Icc x (x + 1), ‖h' t - h' x‖ ≤ M * (t - x) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun t ht => (hd' t ht).hasDerivWithinAt)
      (fun t ht => hM t (Ico_subset_Icc_self ht))
  have B := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun t => h t - ((t - x : ℝ) : ℂ) * h' x) (f' := fun t => h' t - h' x) (C := M)
    (a := x) (b := x + 1)
    (fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => ((t - x : ℝ) : ℂ)) ((1 : ℝ) : ℂ) t :=
        ((hasDerivAt_id t).sub_const x).ofReal_comp
      have := (hd t ht).sub (h1.mul_const (h' x))
      have e : h' t - ((1 : ℝ) : ℂ) * h' x = h' t - h' x := by simp
      exact (this.congr_deriv e).hasDerivWithinAt)
    (fun t ht => by
      have := A t (Ico_subset_Icc_self ht)
      have h2 : t - x ≤ 1 := by linarith [ht.2]
      calc ‖h' t - h' x‖ ≤ M * (t - x) := this
        _ ≤ M * 1 := by gcongr
        _ = M := by ring)
  intro t ht
  have := B t ht
  have h3 : t - x ≤ 1 := by linarith [ht.2]
  have h4 : M * (t - x) ≤ M := by nlinarith [ht.1]
  calc ‖h t - h x - ((t - x : ℝ) : ℂ) * h' x‖
      = ‖h t - ((t - x : ℝ) : ℂ) * h' x - (h x - ((x - x : ℝ) : ℂ) * h' x)‖ := by
        congr 1; simp; ring
    _ ≤ M * (t - x) := this
    _ ≤ M := h4

/-- On `[j, j+1]` with `j ≥ 1`, `t ^ x ≤ 2 ^ |x| * j ^ x`. -/
lemma rpow_le_two_pow {j t : ℝ} (x : ℝ) (hj : 1 ≤ j) (ht : t ∈ Icc j (j + 1)) :
    t ^ x ≤ 2 ^ |x| * j ^ x := by
  have hj0 : 0 < j := by linarith
  have ht0 : 0 < t := by linarith [ht.1]
  have hq1 : 1 ≤ t / j := by rw [le_div_iff₀ hj0]; linarith [ht.1]
  have hq2 : t / j ≤ 2 := by rw [div_le_iff₀ hj0]; linarith [ht.2]
  have : t = j * (t / j) := by field_simp
  rw [this, Real.mul_rpow hj0.le (by linarith), mul_comm]
  gcongr
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact Real.rpow_le_rpow (by linarith) hq2 hx
  · calc (t / j) ^ x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 hx.le
      _ ≤ 2 ^ |x| := Real.one_le_rpow (by norm_num) (abs_nonneg x)

lemma one_add_log_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    1 + Real.log x ≤ (1 + 1 / ε) * x ^ ε := by
  have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ x) hε
  have h2 : 1 ≤ x ^ ε := Real.one_le_rpow hx hε.le
  have : x ^ ε / ε = 1 / ε * x ^ ε := by ring
  nlinarith [one_div_pos.mpr hε]

lemma one_add_log_sq_le {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    (1 + Real.log x) ^ 2 ≤ (1 + 1 / ε) ^ 2 * x ^ (2 * ε) := by
  have h := one_add_log_le hx hε
  have h0 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
  calc (1 + Real.log x) ^ 2 ≤ ((1 + 1 / ε) * x ^ ε) ^ 2 := by gcongr
    _ = (1 + 1 / ε) ^ 2 * x ^ (2 * ε) := by
      rw [mul_pow, mul_comm 2 ε, Real.rpow_mul (by linarith)]; norm_cast

lemma summable_log_sq_rpow {δ : ℝ} (hδ : 0 < δ) :
    Summable (fun j : ℕ => (1 + Real.log ((j : ℝ) + 1)) ^ 2 * ((j : ℝ) + 1) ^ (-1 - δ)) := by
  have hs : Summable (fun j : ℕ => (1 + 1 / (δ / 4)) ^ 2 * ((j : ℝ) + 1) ^ (-1 - δ / 2)) := by
    apply Summable.mul_left
    have := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -1 - δ / 2 < -1))
    simpa using this
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hs
  · have : 0 ≤ ((j : ℝ) + 1) ^ (-1 - δ) := by positivity
    positivity
  · have hx : (1 : ℝ) ≤ (j : ℝ) + 1 := by have := j.cast_nonneg (α := ℝ); linarith
    have h1 := one_add_log_sq_le hx (by linarith : 0 < δ / 4)
    calc (1 + Real.log ((j : ℝ) + 1)) ^ 2 * ((j : ℝ) + 1) ^ (-1 - δ)
        ≤ (1 + 1 / (δ / 4)) ^ 2 * ((j : ℝ) + 1) ^ (2 * (δ / 4)) * ((j : ℝ) + 1) ^ (-1 - δ) := by
          gcongr
      _ = (1 + 1 / (δ / 4)) ^ 2 * ((j : ℝ) + 1) ^ (-1 - δ / 2) := by
          rw [mul_assoc, ← Real.rpow_add (by linarith)]; ring_nf

/-! Derivatives of `t ↦ t ^ a` and `t ↦ t ^ a log t` for real `t > 0`. -/

lemma hasDerivAt_cpow (a : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ a) (a * (t : ℂ) ^ (a - 1)) t := by
  have := (hasStrictDerivAt_cpow_const (c := a) (ofReal_mem_slitPlane.2 ht)).hasDerivAt.comp_ofReal
  simpa using this

lemma hasDerivAt_log_ofReal {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((t : ℂ) ^ (-1 : ℂ)) t := by
  have := (Real.hasDerivAt_log ht.ne').ofReal_comp
  convert this using 1
  rw [cpow_neg_one]; push_cast; rfl

lemma cpow_mul_cpow_neg_one {t : ℝ} (ht : 0 < t) (a : ℂ) :
    (t : ℂ) ^ a * (t : ℂ) ^ (-1 : ℂ) = (t : ℂ) ^ (a - 1) := by
  rw [← cpow_add _ _ (by exact_mod_cast ht.ne')]; ring_nf

lemma norm_cpow_le {j t : ℝ} (z : ℂ) (hj : 1 ≤ j) (ht : t ∈ Icc j (j + 1)) :
    ‖(t : ℂ) ^ z‖ ≤ 2 ^ |z.re| * j ^ z.re := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith [ht.1])]
  exact rpow_le_two_pow _ hj ht

lemma log_le_one_add_log {j t : ℝ} (hj : 1 ≤ j) (ht : t ∈ Icc j (j + 1)) :
    Real.log t ≤ 1 + Real.log j := by
  have hj0 : 0 < j := by linarith
  have : Real.log t ≤ Real.log (2 * j) := Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
  rw [Real.log_mul (by norm_num) hj0.ne'] at this
  have : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  linarith

/-- Taylor bound for `t ^ a` on `[j, j+1]`. -/
lemma taylor_cpow (a : ℂ) {j : ℝ} (hj : 1 ≤ j) :
    ∀ t ∈ Icc j (j + 1), ‖(t : ℂ) ^ a - (j : ℂ) ^ a - ((t - j : ℝ) : ℂ) * (a * (j : ℂ) ^ (a - 1))‖
      ≤ ‖a‖ * ‖a - 1‖ * (2 ^ |(a - 2).re| * j ^ (a - 2).re) := by
  refine taylor2 (h := fun t : ℝ => (t : ℂ) ^ a) (h' := fun t : ℝ => a * (t : ℂ) ^ (a - 1))
    (h'' := fun t : ℝ => a * ((a - 1) * (t : ℂ) ^ (a - 1 - 1))) ?_ ?_ ?_
  · intro t ht; exact hasDerivAt_cpow a (by linarith [ht.1])
  · intro t ht; exact (hasDerivAt_cpow (a - 1) (by linarith [ht.1])).const_mul a
  · intro t ht
    have : a - 1 - 1 = a - 2 := by ring
    rw [this, norm_mul, norm_mul, ← mul_assoc]
    gcongr
    exact norm_cpow_le _ hj ht

/-- Taylor bound for `t ^ a log t` on `[j, j+1]`. -/
lemma taylor_cpow_log (a : ℂ) {j : ℝ} (hj : 1 ≤ j) :
    ∀ t ∈ Icc j (j + 1), ‖(t : ℂ) ^ a * (Real.log t : ℂ) - (j : ℂ) ^ a * (Real.log j : ℂ)
        - ((t - j : ℝ) : ℂ) * (a * (j : ℂ) ^ (a - 1) * (Real.log j : ℂ) + (j : ℂ) ^ (a - 1))‖
      ≤ (‖a‖ * ‖a - 1‖ * (1 + Real.log j) + ‖a‖ + ‖a - 1‖) * (2 ^ |(a - 2).re| * j ^ (a - 2).re) := by
  refine taylor2 (h := fun t : ℝ => (t : ℂ) ^ a * (Real.log t : ℂ))
    (h' := fun t : ℝ => a * (t : ℂ) ^ (a - 1) * (Real.log t : ℂ) + (t : ℂ) ^ (a - 1))
    (h'' := fun t : ℝ => (a * (a - 1) * (Real.log t : ℂ) + a + (a - 1)) * (t : ℂ) ^ (a - 2)) ?_ ?_ ?_
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have e : a * (t : ℂ) ^ (a - 1) * (Real.log t : ℂ) + (t : ℂ) ^ a * (t : ℂ) ^ (-1 : ℂ)
        = a * (t : ℂ) ^ (a - 1) * (Real.log t : ℂ) + (t : ℂ) ^ (a - 1) := by
      rw [cpow_mul_cpow_neg_one ht0]
    exact ((hasDerivAt_cpow a ht0).mul (hasDerivAt_log_ofReal ht0)).congr_deriv e
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have h1 := ((hasDerivAt_cpow (a - 1) ht0).const_mul a).mul (hasDerivAt_log_ofReal ht0)
    have h2 := hasDerivAt_cpow (a - 1) ht0
    have e1 : (t : ℂ) ^ (a - 1) * (t : ℂ) ^ (-1 : ℂ) = (t : ℂ) ^ (a - 2) := by
      rw [cpow_mul_cpow_neg_one ht0]; ring_nf
    have e2 : a - 1 - 1 = a - 2 := by ring
    have e : a * ((a - 1) * (t : ℂ) ^ (a - 1 - 1)) * (Real.log t : ℂ)
        + a * (t : ℂ) ^ (a - 1) * (t : ℂ) ^ (-1 : ℂ) + (a - 1) * (t : ℂ) ^ (a - 1 - 1)
        = (a * (a - 1) * (Real.log t : ℂ) + a + (a - 1)) * (t : ℂ) ^ (a - 2) := by
      rw [e2, mul_assoc a ((t : ℂ) ^ (a - 1)), e1]; ring
    exact (h1.add h2).congr_deriv e
  · intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [norm_mul]
    have hlj : 0 ≤ Real.log j := Real.log_nonneg hj
    refine mul_le_mul ?_ (norm_cpow_le _ hj ht) (norm_nonneg _) (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)) (norm_nonneg _))
      (norm_nonneg _))
    · calc ‖a * (a - 1) * (Real.log t : ℂ) + a + (a - 1)‖
          ≤ ‖a * (a - 1) * (Real.log t : ℂ)‖ + ‖a‖ + ‖a - 1‖ := norm_add₃_le
        _ = ‖a‖ * ‖a - 1‖ * |Real.log t| + ‖a‖ + ‖a - 1‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ‖a‖ * ‖a - 1‖ * (1 + Real.log j) + ‖a‖ + ‖a - 1‖ := by
          have h0 : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
          rw [abs_of_nonneg h0]
          gcongr
          exact log_le_one_add_log hj ht

end HoltzRH.Quad

set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3

namespace HoltzRH.Quad
open GRHLean
open Finset

variable (d : Nat.Primes)

noncomputable def lam (k : ℕ) : ℝ := lambdaClass d Q k
noncomputable def S0 (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, lam d k / k
noncomputable def S1 (n : ℕ) : ℝ := ∑ k ∈ Icc 1 n, lam d k
noncomputable def cR : ℝ := (logDerivMean d Q 1).re
noncomputable def phiQ : ℝ := (Nat.totient Q : ℝ)

lemma phiQ_ge_one : 1 ≤ phiQ := by
  unfold phiQ
  have : 0 < Nat.totient Q := Nat.totient_pos.2 (by norm_num)
  exact_mod_cast this

lemma mulChar_int_vals {p : ℕ} [Fact p.Prime] (χ : MulChar (ZMod p) ℤ) (a : ZMod p) :
    χ a = 0 ∨ χ a = 1 ∨ χ a = -1 := by
  by_cases ha : a = 0
  · left; rw [ha]; exact χ.map_zero
  · right
    have h : χ a * χ a⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    exact Int.eq_one_or_neg_one_of_mul_eq_one h

lemma chi_bounds (k : ℕ) : -1 ≤ ((chiK (d : ℕ) (k : ZMod d) : ℤ) : ℝ) ∧
    ((chiK (d : ℕ) (k : ZMod d) : ℤ) : ℝ) ≤ 1 := by
  rcases mulChar_int_vals (chiK (d : ℕ)) (k : ZMod d) with h' | h' | h' <;>
    rw [h'] <;> norm_num

lemma lam_nonneg (k : ℕ) : 0 ≤ lam d k := by
  unfold lam lambdaClass
  have := (chi_bounds d k).2
  have h0 := ArithmeticFunction.vonMangoldt.residueClass_nonneg (q := Q) (a := 1) k
  apply mul_nonneg h0; linarith

lemma lam_le (k : ℕ) : lam d k ≤ 2 * Real.log k := by
  unfold lam lambdaClass
  have := (chi_bounds d k).1
  have h0 := ArithmeticFunction.vonMangoldt.residueClass_nonneg (q := Q) (a := 1) k
  have h1 := ArithmeticFunction.vonMangoldt.residueClass_le (q := Q) (a := 1) k
  have h2 := ArithmeticFunction.vonMangoldt_le_log (n := k)
  nlinarith

lemma R_eq {y : ℝ} (hy : 0 < y) :
    R d y = S0 d ⌊y⌋₊ - S1 d ⌊y⌋₊ / y - Real.log y / phiQ - cR d := by
  have hs : ∑ k ∈ Icc 1 ⌊y⌋₊, lambdaClass d Q k / k * (k : ℝ) = ∑ k ∈ Icc 1 ⌊y⌋₊, lam d k := by
    apply Finset.sum_congr rfl
    intro k hk
    have : (k : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hk).1; exact_mod_cast (by omega : k ≠ 0)
    unfold lam; field_simp
  unfold R primeError lambdaSum S0 S1 cR phiQ
  simp only [pow_zero, div_one, mul_one, pow_one]
  rw [hs]
  rfl

lemma sum_Icc_sub {f : ℕ → ℝ} {N n : ℕ} (h : N ≤ n) :
    ∑ k ∈ Icc 1 n, f k - ∑ k ∈ Icc 1 N, f k = ∑ k ∈ Ioc N n, f k := by
  have e : ∀ m, Icc 1 m = Ioc 0 m := fun m => by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [e, e, ← Finset.sum_Ioc_consecutive f (Nat.zero_le N) h]; ring

lemma S0_nonneg (n : ℕ) : 0 ≤ S0 d n :=
  Finset.sum_nonneg fun k _ => div_nonneg (lam_nonneg d k) (Nat.cast_nonneg k)

lemma S0_le (n : ℕ) : S0 d n ≤ 2 * Real.log n * (1 + Real.log n) := by
  have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  calc S0 d n ≤ ∑ k ∈ Icc 1 n, 2 * Real.log n * (1 / (k : ℝ)) := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 := (Finset.mem_Icc.1 hk)
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        rw [div_eq_mul_one_div]
        gcongr
        calc lam d k ≤ 2 * Real.log k := lam_le d k
          _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left
              (Real.log_le_log hkpos (by exact_mod_cast hk1.2)) (by norm_num)
    _ = 2 * Real.log n * ∑ k ∈ Icc 1 n, (1 / (k : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 2 * Real.log n * (1 + Real.log n) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        have h := harmonic_le_one_add_log n
        rw [harmonic_eq_sum_Icc] at h
        push_cast at h
        simpa [one_div] using h

lemma S1_le (n : ℕ) : S1 d n ≤ 2 * n * Real.log n := by
  calc S1 d n ≤ ∑ k ∈ Icc 1 n, 2 * Real.log n := by
        apply Finset.sum_le_sum
        intro k hk
        have hk1 := (Finset.mem_Icc.1 hk)
        have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        calc lam d k ≤ 2 * Real.log k := lam_le d k
          _ ≤ 2 * Real.log n := mul_le_mul_of_nonneg_left
              (Real.log_le_log hkpos (by exact_mod_cast hk1.2)) (by norm_num)
    _ = 2 * n * Real.log n := by simp; ring

/-- `|R(y)| ≤ C (1 + log y)²` for `y ≥ 1`. -/
lemma abs_R_le {y : ℝ} (hy : 1 ≤ y) :
    |R d y| ≤ (3 + |cR d|) * (1 + Real.log y) ^ 2 := by
  have hy0 : 0 < y := by linarith
  have hL : 0 ≤ Real.log y := Real.log_nonneg hy
  set n := ⌊y⌋₊ with hn
  have hny : (n : ℝ) ≤ y := Nat.floor_le hy0.le
  have hlogn : Real.log n ≤ Real.log y := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h]; simp [hL]
    · exact Real.log_le_log (by exact_mod_cast h) hny
  have hlogn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- the prime sum part lies in `[0, S0 n]`
  have hsum : S0 d n - S1 d n / y = ∑ k ∈ Icc 1 n, lam d k * (1 / k - 1 / y) := by
    unfold S0 S1; rw [Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro k _; ring
  have hP0 : 0 ≤ S0 d n - S1 d n / y := by
    rw [hsum]; apply Finset.sum_nonneg; intro k hk
    have hk1 := (Finset.mem_Icc.1 hk)
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hky : (k : ℝ) ≤ y := le_trans (by exact_mod_cast hk1.2) hny
    apply mul_nonneg (lam_nonneg d k)
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hkpos hky
  have hP1 : S0 d n - S1 d n / y ≤ 2 * Real.log y * (1 + Real.log y) := by
    have h1 : 0 ≤ S1 d n / y := div_nonneg (Finset.sum_nonneg fun k _ => lam_nonneg d k) hy0.le
    have h2 := S0_le d n
    have h3 : 2 * Real.log n * (1 + Real.log n) ≤ 2 * Real.log y * (1 + Real.log y) := by
      nlinarith [mul_le_mul hlogn hlogn hlogn0 hL]
    linarith
  have hlg : 0 ≤ Real.log y / phiQ ∧ Real.log y / phiQ ≤ Real.log y := by
    have := phiQ_ge_one
    exact ⟨div_nonneg hL (by linarith), div_le_self hL this⟩
  rw [R_eq d hy0, ← hn]
  have hc := abs_nonneg (cR d)
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le (cR d), le_abs_self (cR d)]
  · nlinarith [neg_abs_le (cR d), le_abs_self (cR d)]

/-- The local remainder: on `[j, j+1]`, `R(t⁴)` differs from the smooth function
`S0(j⁴) − c − S1(j⁴)/t⁴ − log(t⁴)/φ(Q)` by `O(log j / j²)`. -/
lemma K_bound {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ Set.Icc (j : ℝ) (j + 1)) :
    |R d (t ^ 4) - (S0 d (j ^ 4) - cR d - S1 d (j ^ 4) / t ^ 4 - Real.log (t ^ 4) / phiQ)|
      ≤ 1800 * (1 + Real.log j) / (j : ℝ) ^ 2 := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have ht0 : 0 < t := by linarith [ht.1]
  have ht4 : 0 < t ^ 4 := by positivity
  set N := j ^ 4 with hN
  set n := ⌊t ^ 4⌋₊ with hn
  have hNn : N ≤ n := by
    apply Nat.le_floor; rw [hN]; push_cast; exact pow_le_pow_left₀ (by linarith) ht.1 4
  have hnt : (n : ℝ) ≤ t ^ 4 := Nat.floor_le ht4.le
  have hnM : n ≤ (j + 1) ^ 4 := by
    apply Nat.floor_le_of_le; push_cast; exact pow_le_pow_left₀ ht0.le ht.2 4
  have hdiff : R d (t ^ 4) - (S0 d N - cR d - S1 d N / t ^ 4 - Real.log (t ^ 4) / phiQ)
      = ∑ k ∈ Ioc N n, lam d k * (1 / k - 1 / t ^ 4) := by
    rw [R_eq d ht4, ← hn]
    have e0 := sum_Icc_sub (f := fun k => lam d k / k) hNn
    have e1 := sum_Icc_sub (f := fun k => lam d k) hNn
    unfold S0 S1
    have : ∑ k ∈ Ioc N n, lam d k * (1 / k - 1 / t ^ 4)
        = ∑ k ∈ Ioc N n, lam d k / k - (∑ k ∈ Ioc N n, lam d k) / t ^ 4 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [this, ← e0, ← e1]; ring
  rw [hdiff]
  have hlogj : 0 ≤ Real.log j := Real.log_natCast_nonneg j
  have hterm : ∀ k ∈ Ioc N n, |lam d k * (1 / k - 1 / t ^ 4)| ≤ 120 * (1 + Real.log j) / (j : ℝ) ^ 5 := by
    intro k hk
    have hk1 := Finset.mem_Ioc.1 hk
    have hkN : (j : ℝ) ^ 4 ≤ k := by exact_mod_cast hk1.1.le
    have hkpos : (0 : ℝ) < k := by
      have : (0 : ℝ) < (j : ℝ) ^ 4 := by positivity
      linarith
    have hkt : (k : ℝ) ≤ t ^ 4 := le_trans (by exact_mod_cast hk1.2) hnt
    have hA0 : 0 ≤ 1 / (k : ℝ) - 1 / t ^ 4 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le hkpos hkt
    have hA1 : 1 / (k : ℝ) - 1 / t ^ 4 ≤ 15 / (j : ℝ) ^ 5 := by
      have e1 : 1 / (k : ℝ) ≤ 1 / (j : ℝ) ^ 4 := one_div_le_one_div_of_le (by positivity) hkN
      have e2 : 1 / ((j : ℝ) + 1) ^ 4 ≤ 1 / t ^ 4 :=
        one_div_le_one_div_of_le ht4 (pow_le_pow_left₀ ht0.le ht.2 4)
      have e3 : 1 / (j : ℝ) ^ 4 - 1 / ((j : ℝ) + 1) ^ 4 ≤ 15 / (j : ℝ) ^ 5 := by
        have hjp : (0 : ℝ) < j := by linarith
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hjp 3, pow_pos hjp 4, pow_pos hjp 5, pow_pos hjp 6, pow_pos hjp 7,
          pow_pos hjp 8, pow_pos hjp 9, pow_pos hjp 2]
      linarith
    have hlam : lam d k ≤ 8 * (1 + Real.log j) := by
      have := lam_le d k
      have h2 : Real.log k ≤ Real.log (t ^ 4) := Real.log_le_log hkpos hkt
      have h3 : Real.log (t ^ 4) = 4 * Real.log t := by
        rw [Real.log_pow]; norm_num
      have h4 : Real.log t ≤ 1 + Real.log j := by
        have hj0 : (0 : ℝ) < j := by linarith
        have : Real.log t ≤ Real.log (2 * j) := Real.log_le_log ht0 (by linarith [ht.2])
        rw [Real.log_mul (by norm_num) hj0.ne'] at this
        have : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
        linarith
      linarith
    rw [abs_of_nonneg (mul_nonneg (lam_nonneg d k) hA0)]
    calc lam d k * (1 / k - 1 / t ^ 4) ≤ (8 * (1 + Real.log j)) * (15 / (j : ℝ) ^ 5) := by
          apply mul_le_mul hlam hA1 hA0; linarith
      _ = 120 * (1 + Real.log j) / (j : ℝ) ^ 5 := by ring
  have hcard : ((Ioc N n).card : ℝ) ≤ 15 * (j : ℝ) ^ 3 := by
    rw [Nat.card_Ioc]
    have : n - N ≤ (j + 1) ^ 4 - j ^ 4 := by omega
    have h2 : (j + 1) ^ 4 - j ^ 4 ≤ 15 * j ^ 3 := by
      have : (j + 1) ^ 4 = j ^ 4 + (4 * j ^ 3 + 6 * j ^ 2 + 4 * j + 1) := by ring
      rw [this, Nat.add_sub_cancel_left]
      nlinarith [Nat.pow_le_pow_left hj 2, Nat.pow_le_pow_left hj 3, Nat.one_le_pow 2 j hj,
        Nat.one_le_pow 3 j hj]
    exact_mod_cast this.trans h2
  calc |∑ k ∈ Ioc N n, lam d k * (1 / k - 1 / t ^ 4)|
      ≤ ∑ k ∈ Ioc N n, |lam d k * (1 / k - 1 / t ^ 4)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Ioc N n, 120 * (1 + Real.log j) / (j : ℝ) ^ 5 := Finset.sum_le_sum hterm
    _ = (Ioc N n).card * (120 * (1 + Real.log j) / (j : ℝ) ^ 5) := by simp
    _ ≤ (15 * (j : ℝ) ^ 3) * (120 * (1 + Real.log j) / (j : ℝ) ^ 5) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg (by linarith) (by positivity))
    _ = 1800 * (1 + Real.log j) / (j : ℝ) ^ 2 := by
        have hj0 : (j : ℝ) ≠ 0 := by positivity
        field_simp; ring

end HoltzRH.Quad

/-! ## Part C: the sampled function `f_s(t) = 4 t^{3-4s} R(t⁴)` and the trapezoid errors -/

namespace HoltzRH.Quad
open GRHLean
open Complex Set Filter MeasureTheory intervalIntegral Topology

variable (d : Nat.Primes)

lemma measurable_lambdaSum (r : ℕ) : Measurable (fun y : ℝ => lambdaSum d Q r y) := by
  unfold lambdaSum
  have h1 : Measurable (fun y : ℝ => ∑ k ∈ Finset.Icc 1 ⌊y⌋₊, lambdaClass d Q k / k * (k : ℝ) ^ r) :=
    (measurable_from_nat (f := fun n : ℕ => ∑ k ∈ Finset.Icc 1 n,
      lambdaClass d Q k / k * (k : ℝ) ^ r)).comp Nat.measurable_floor
  exact h1.div (measurable_id.pow_const r)

lemma measurable_R : Measurable (R d) := by
  unfold R primeError
  exact (((measurable_lambdaSum d 0).sub (measurable_lambdaSum d 1)).sub
    (Real.measurable_log.div_const _)).sub_const _

/-- `f_s(t) = 4 t^{3-4s} R(t⁴)`. -/
noncomputable def fs (s : ℂ) (t : ℝ) : ℂ := 4 * (t : ℂ) ^ (3 - 4 * s) * (R d (t ^ 4) : ℂ)

lemma measurable_fs (s : ℂ) : Measurable (fs d s) := by
  unfold fs
  refine (measurable_const.mul (Complex.measurable_ofReal.pow_const _)).mul ?_
  exact Complex.measurable_ofReal.comp ((measurable_R d).comp (measurable_id.pow_const 4))

/-- The constant of `abs_R_le`. -/
noncomputable def CR : ℝ := 3 + |cR d|

lemma CR_nonneg : 0 ≤ CR d := by unfold CR; positivity

lemma norm_fs_le (s : ℂ) {t : ℝ} (ht : 1 ≤ t) :
    ‖fs d s t‖ ≤ 64 * CR d * (1 + Real.log t) ^ 2 * t ^ (3 - 4 * s.re) := by
  have ht0 : 0 < t := by linarith
  unfold fs
  rw [norm_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos ht0, Complex.norm_real, Real.norm_eq_abs]
  have hR := abs_R_le d (y := t ^ 4) (one_le_pow₀ ht)
  rw [Real.log_pow] at hR
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht
  have hre : (3 - 4 * s).re = 3 - 4 * s.re := by simp
  rw [hre]
  have hp : 0 ≤ t ^ (3 - 4 * s.re) := by positivity
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have h16 : (1 + (4 : ℕ) * Real.log t) ^ 2 ≤ 16 * (1 + Real.log t) ^ 2 := by push_cast; nlinarith
  have hC := CR_nonneg d
  have hRb : |R d (t ^ 4)| ≤ CR d * (16 * (1 + Real.log t) ^ 2) :=
    hR.trans (mul_le_mul_of_nonneg_left h16 hC)
  calc 4 * t ^ (3 - 4 * s.re) * |R d (t ^ 4)|
      ≤ 4 * t ^ (3 - 4 * s.re) * (CR d * (16 * (1 + Real.log t) ^ 2)) :=
        mul_le_mul_of_nonneg_left hRb (mul_nonneg (by norm_num) (Real.rpow_nonneg ht0.le _))
    _ = 64 * CR d * (1 + Real.log t) ^ 2 * t ^ (3 - 4 * s.re) := by ring

lemma fs_intervalIntegrable (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    IntervalIntegrable (fs d s) volume x (x + 1) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  refine Measure.integrableOn_of_bounded (M := 64 * CR d * (1 + Real.log (x + 1)) ^ 2 *
      (2 ^ |3 - 4 * s.re| * x ^ (3 - 4 * s.re))) measure_Ioc_lt_top.ne
    (measurable_fs d s).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  have ht1 : 1 ≤ t := by linarith [ht.1]
  refine (norm_fs_le d s ht1).trans ?_
  have hC := CR_nonneg d
  have hL : 0 ≤ Real.log t := Real.log_nonneg ht1
  have h1 : (1 + Real.log t) ^ 2 ≤ (1 + Real.log (x + 1)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.log_le_log (by linarith) ht.2]) 2
  have h2 : t ^ (3 - 4 * s.re) ≤ 2 ^ |3 - 4 * s.re| * x ^ (3 - 4 * s.re) :=
    rpow_le_two_pow _ hx ⟨ht.1.le, ht.2⟩
  have h3 : 0 ≤ 64 * CR d := by linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 h3) h2 (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg h3 (by positivity))

/-- The integral of `f_s` over `[j+1, j+2]`. -/
noncomputable def Iint (j : ℕ) (s : ℂ) : ℂ := ∫ t in ((j : ℝ) + 1)..((j : ℝ) + 1 + 1), fs d s t

/-- The trapezoid error on `[j+1, j+2]`. -/
noncomputable def E (j : ℕ) (s : ℂ) : ℂ :=
  Iint d j s - (fs d s ((j : ℝ) + 1) + fs d s ((j : ℝ) + 1 + 1)) / 2

/-! ### Holomorphy of each trapezoid error, via the Mellin transform -/

noncomputable def gI (j : ℕ) : ℝ → ℂ :=
  Set.indicator (Ioc ((j : ℝ) + 1) ((j : ℝ) + 1 + 1)) (fun t => 4 * (R d (t ^ 4) : ℂ))

lemma integrable_gI (j : ℕ) : Integrable (gI d j) := by
  unfold gI
  rw [integrable_indicator_iff measurableSet_Ioc]
  set L := Real.log (((j : ℝ) + 1 + 1) ^ 4) with hLdef
  refine Measure.integrableOn_of_bounded (M := 4 * (CR d * (1 + L) ^ 2)) measure_Ioc_lt_top.ne ?_ ?_
  · exact (measurable_const.mul (Complex.measurable_ofReal.comp
      ((measurable_R d).comp (measurable_id.pow_const 4)))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    have ht1 : 1 ≤ t := by linarith [ht.1, j.cast_nonneg (α := ℝ)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    rw [h4]
    have hl0 : 0 ≤ Real.log (t ^ 4) := Real.log_nonneg (one_le_pow₀ ht1)
    have hl : Real.log (t ^ 4) ≤ L :=
      Real.log_le_log (by positivity) (pow_le_pow_left₀ (by linarith) ht.2 4)
    have hsq : (1 + Real.log (t ^ 4)) ^ 2 ≤ (1 + L) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have hC := CR_nonneg d
    have hR := abs_R_le d (y := t ^ 4) (one_le_pow₀ ht1)
    have : |R d (t ^ 4)| ≤ CR d * (1 + L) ^ 2 :=
      hR.trans (by unfold CR at hC ⊢; exact mul_le_mul_of_nonneg_left hsq hC)
    linarith

lemma Iint_eq_mellin (j : ℕ) (s : ℂ) : Iint d j s = mellin (gI d j) (4 - 4 * s) := by
  unfold Iint mellin
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hfun : (fun t : ℝ => (t : ℂ) ^ (4 - 4 * s - 1) • gI d j t)
      = Set.indicator (Ioc ((j : ℝ) + 1) ((j : ℝ) + 1 + 1)) (fs d s) := by
    funext t
    unfold gI
    by_cases ht : t ∈ Ioc ((j : ℝ) + 1) ((j : ℝ) + 1 + 1)
    · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, smul_eq_mul,
        show (4 : ℂ) - 4 * s - 1 = 3 - 4 * s by ring]
      unfold fs; ring
    · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, smul_zero]
  have hsub : Ioi (0 : ℝ) ∩ Ioc ((j : ℝ) + 1) ((j : ℝ) + 1 + 1) = Ioc ((j : ℝ) + 1) ((j : ℝ) + 1 + 1) := by
    apply Set.inter_eq_right.2
    intro t ht; simp only [mem_Ioi]; linarith [ht.1, j.cast_nonneg (α := ℝ)]
  rw [hfun, setIntegral_indicator measurableSet_Ioc, hsub]

lemma differentiable_Iint (j : ℕ) : Differentiable ℂ (Iint d j) := by
  intro s
  have hfun : Iint d j = fun s => mellin (gI d j) (4 - 4 * s) := funext (Iint_eq_mellin d j)
  rw [hfun]
  have hzero_top : gI d j =ᶠ[atTop] (fun _ => (0 : ℂ)) := by
    filter_upwards [eventually_gt_atTop ((j : ℝ) + 1 + 1)] with t ht
    unfold gI; rw [Set.indicator_of_notMem]; intro h; linarith [h.2]
  have hzero_bot : gI d j =ᶠ[𝓝[>] 0] (fun _ => (0 : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))] with t ht
    unfold gI; rw [Set.indicator_of_notMem]; intro h; linarith [h.1, j.cast_nonneg (α := ℝ)]
  have hm : DifferentiableAt ℂ (mellin (gI d j)) (4 - 4 * s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := (4 - 4 * s).re + 1) (b := (4 - 4 * s).re - 1)
      ((integrable_gI d j).locallyIntegrable.locallyIntegrableOn _) ?_ (by linarith) ?_ (by linarith)
    · exact (Asymptotics.isBigO_zero _ _).congr' hzero_top.symm EventuallyEq.rfl
    · exact (Asymptotics.isBigO_zero _ _).congr' hzero_bot.symm EventuallyEq.rfl
  have hg : DifferentiableAt ℂ (fun s : ℂ => 4 - 4 * s) s := by fun_prop
  have := DifferentiableAt.comp (g := mellin (gI d j)) (f := fun s : ℂ => 4 - 4 * s) s hm hg
  exact this

lemma differentiable_fs_const {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s => fs d s x) := by
  intro s
  unfold fs
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (3 - 4 * s)) s :=
    ((differentiableAt_const _).sub (differentiableAt_id.const_mul 4)).const_cpow (Or.inl hx')
  exact ((differentiableAt_const _).mul this).mul (differentiableAt_const _)

lemma differentiable_E (j : ℕ) : Differentiable ℂ (E d j) := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 1 + 1 := by positivity
  unfold E
  exact (differentiable_Iint d j).sub
    (((differentiable_fs_const d h1).add (differentiable_fs_const d h2)).div_const 2)

end HoltzRH.Quad

/-! ## Part D: the per-interval trapezoid estimate -/

namespace HoltzRH.Quad
open GRHLean
open Complex Set Filter MeasureTheory intervalIntegral Topology

variable (d : Nat.Primes)

/-- Splitting `f_s` on `[j, j+1]` into an explicit smooth part and a small remainder. -/
lemma fs_decomp (s : ℂ) (A0 S : ℝ) {t : ℝ} (ht : 0 < t) :
    fs d s t = ((4 * A0 : ℝ) : ℂ) * (t : ℂ) ^ (3 - 4 * s)
      - ((4 * S : ℝ) : ℂ) * (t : ℂ) ^ (3 - 4 * s - 4)
      - ((16 / phiQ : ℝ) : ℂ) * ((t : ℂ) ^ (3 - 4 * s) * (Real.log t : ℂ))
      + 4 * (t : ℂ) ^ (3 - 4 * s) *
        ((R d (t ^ 4) - (A0 - S / t ^ 4 - Real.log (t ^ 4) / phiQ) : ℝ) : ℂ) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e1 : (t : ℂ) ^ (3 - 4 * s - 4) = (t : ℂ) ^ (3 - 4 * s) / (t : ℂ) ^ (4 : ℕ) := by
    rw [cpow_sub _ _ ht']
    congr 1
    exact_mod_cast cpow_natCast (t : ℂ) 4
  have e2 : Real.log (t ^ 4) = 4 * Real.log t := by rw [Real.log_pow]; norm_num
  unfold fs
  rw [e1, e2]
  push_cast
  ring

lemma norm5 (u v w p q : ℂ) : ‖u - v - w + (p - q)‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ + (‖p‖ + ‖q‖) := by
  have := norm_add_le (u - v - w) (p - q)
  have := norm_sub_le (u - v) w
  have := norm_sub_le u v
  have := norm_sub_le p q
  linarith

noncomputable def Cst (B : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (3 + 4 * B) * (4 * (32 + |cR d|) * (3 + 4 * B) ^ 2 + 32 * (3 + 4 * B) ^ 2
    + 16 * ((3 + 4 * B) ^ 2 + 2 * (3 + 4 * B)) + 14400)

lemma Cst_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ Cst d B := by
  unfold Cst; positivity

/-- **Key estimate.** The trapezoid error of `f_s` on `[m, m+1]` is
`O_B((1 + log m)² m^{1-4 Re s})`, uniformly for `‖s‖ ≤ B`. -/
lemma trap_error_bound {m : ℕ} (hm : 1 ≤ m) (s : ℂ) {B : ℝ} (hB : ‖s‖ ≤ B) :
    ‖(∫ t in (m : ℝ)..(m : ℝ) + 1, fs d s t) - (fs d s m + fs d s ((m : ℝ) + 1)) / 2‖
      ≤ Cst d B * (1 + Real.log m) ^ 2 * (m : ℝ) ^ (1 - 4 * s.re) := by
  have hx1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 : (0 : ℝ) < m := by linarith
  have hL0 : 0 ≤ Real.log m := Real.log_nonneg hx1
  have hB0 : 0 ≤ B := (norm_nonneg s).trans hB
  obtain ⟨hσ1, hσ2⟩ := abs_le.1 ((abs_re_le_norm s).trans hB)
  obtain ⟨Aa, hAa⟩ : ∃ Aa : ℝ, Aa = 3 + 4 * B := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (2 : ℝ) ^ (3 + 4 * B) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (m : ℝ) ^ (1 - 4 * s.re) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (1 + Real.log m) ^ 2 * P * X := ⟨_, rfl⟩
  have hAa0 : 0 ≤ Aa := by rw [hAa]; linarith
  have hP1 : 1 ≤ P := by rw [hP]; exact Real.one_le_rpow (by norm_num) (by linarith)
  have hX0 : 0 < X := by rw [hX]; exact Real.rpow_pos_of_pos hx0 _
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have h2P : ∀ y : ℝ, |y| ≤ 3 + 4 * B → (2 : ℝ) ^ |y| ≤ P := fun y hy => by
    rw [hP]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hy
  have e1 : |1 - 4 * s.re| ≤ 3 + 4 * B := by rw [abs_le]; constructor <;> linarith
  have e2 : |-3 - 4 * s.re| ≤ 3 + 4 * B := by rw [abs_le]; constructor <;> linarith
  have e3 : |3 - 4 * s.re| ≤ 3 + 4 * B := by rw [abs_le]; constructor <;> linarith
  have nc : ∀ c : ℂ, ‖c‖ ≤ 3 → ‖c - 4 * s‖ ≤ Aa := fun c hc => by
    have h4 : ‖(4 : ℂ)‖ = 4 := by simp
    calc ‖c - 4 * s‖ ≤ ‖c‖ + ‖4 * s‖ := norm_sub_le _ _
      _ = ‖c‖ + 4 * ‖s‖ := by rw [norm_mul, h4]
      _ ≤ Aa := by rw [hAa]; linarith
  have na : ‖3 - 4 * s‖ ≤ Aa := nc 3 (by norm_num)
  have na1 : ‖3 - 4 * s - 1‖ ≤ Aa := by
    rw [show (3 : ℂ) - 4 * s - 1 = 2 - 4 * s by ring]; exact nc 2 (by norm_num)
  have na4 : ‖3 - 4 * s - 4‖ ≤ Aa := by
    rw [show (3 : ℂ) - 4 * s - 4 = -1 - 4 * s by ring]; exact nc (-1) (by norm_num)
  have na5 : ‖3 - 4 * s - 4 - 1‖ ≤ Aa := by
    rw [show (3 : ℂ) - 4 * s - 4 - 1 = -2 - 4 * s by ring]; exact nc (-2) (by norm_num)
  have re1 : (3 - 4 * s - 2).re = 1 - 4 * s.re := by simp <;> ring
  have re2 : (3 - 4 * s - 4 - 2).re = -3 - 4 * s.re := by simp <;> ring
  have re3 : (3 - 4 * s).re = 3 - 4 * s.re := by simp <;> ring
  -- the constants of the smooth part
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = S0 d (m ^ 4) - cR d := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = S1 d (m ^ 4) := ⟨_, rfl⟩
  have hlog4 : Real.log (((m ^ 4 : ℕ) : ℝ)) = 4 * Real.log m := by
    push_cast; rw [Real.log_pow]; norm_num
  have hA0b : |A0| ≤ (32 + |cR d|) * (1 + Real.log m) ^ 2 := by
    have h1 := S0_le d (m ^ 4)
    have h2 := S0_nonneg d (m ^ 4)
    rw [hlog4] at h1
    have h3 : 1 ≤ (1 + Real.log m) ^ 2 := by nlinarith
    rw [hA0, abs_le]
    have h4 := mul_nonneg (abs_nonneg (cR d)) (by linarith : 0 ≤ (1 + Real.log m) ^ 2 - 1)
    constructor <;> nlinarith [abs_nonneg (cR d), neg_abs_le (cR d), le_abs_self (cR d)]
  have hS0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun k _ => lam_nonneg d k
  have hSb : S ≤ 8 * (m : ℝ) ^ 4 * Real.log m := by
    have h1 := S1_le d (m ^ 4)
    rw [hlog4] at h1; rw [hS]; push_cast at h1; linarith
  have hφ1 := phiQ_ge_one
  set a : ℂ := 3 - 4 * s with ha
  -- the derivative of the smooth part at `m`
  obtain ⟨D, hD⟩ : ∃ D : ℂ, D = ((4 * A0 : ℝ) : ℂ) * (a * ((m : ℝ) : ℂ) ^ (a - 1))
      - ((4 * S : ℝ) : ℂ) * ((a - 4) * ((m : ℝ) : ℂ) ^ (a - 4 - 1))
      - ((16 / phiQ : ℝ) : ℂ) * (a * ((m : ℝ) : ℂ) ^ (a - 1) * (Real.log (m : ℝ) : ℂ) + ((m : ℝ) : ℂ) ^ (a - 1)) :=
    ⟨_, rfl⟩
  have key : ∀ t ∈ Icc (m : ℝ) ((m : ℝ) + 1), ‖fs d s t - fs d s (m : ℝ) - ((t - (m : ℝ) : ℝ) : ℂ) * D‖ ≤
      (4 * (32 + |cR d|) * Aa ^ 2 + 32 * Aa ^ 2 + 16 * (Aa ^ 2 + 2 * Aa) + 14400) * Q := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have et := fs_decomp d s A0 S ht0
    have ex := fs_decomp d s A0 S hx0
    rw [← ha] at et ex
    obtain ⟨Kt, hKt⟩ : ∃ K : ℝ, K = R d (t ^ 4) - (A0 - S / t ^ 4 - Real.log (t ^ 4) / phiQ) :=
      ⟨_, rfl⟩
    obtain ⟨Kx, hKx⟩ : ∃ K : ℝ, K = R d ((m : ℝ) ^ 4) - (A0 - S / (m : ℝ) ^ 4 - Real.log ((m : ℝ) ^ 4) / phiQ) :=
      ⟨_, rfl⟩
    rw [← hKt] at et
    rw [← hKx] at ex
    have hKtb : |Kt| ≤ 1800 * (1 + Real.log (m : ℝ)) / (m : ℝ) ^ 2 := by
      rw [hKt, hA0, hS]
      have := K_bound d hm (t := t) ht
      first | exact this | (convert this using 2; ring)
    have hKxb : |Kx| ≤ 1800 * (1 + Real.log (m : ℝ)) / (m : ℝ) ^ 2 := by
      rw [hKx, hA0, hS]
      have := K_bound d hm (t := (m : ℝ)) ⟨le_rfl, by linarith⟩
      first | exact this | (convert this using 2; ring)
    set T1 := (t : ℂ) ^ a - ((m : ℝ) : ℂ) ^ a - ((t - (m : ℝ) : ℝ) : ℂ) * (a * ((m : ℝ) : ℂ) ^ (a - 1)) with hT1
    set T2 := (t : ℂ) ^ (a - 4) - ((m : ℝ) : ℂ) ^ (a - 4) - ((t - (m : ℝ) : ℝ) : ℂ) * ((a - 4) * ((m : ℝ) : ℂ) ^ (a - 4 - 1))
      with hT2
    set T3 := (t : ℂ) ^ a * (Real.log t : ℂ) - ((m : ℝ) : ℂ) ^ a * (Real.log (m : ℝ) : ℂ)
      - ((t - (m : ℝ) : ℝ) : ℂ) * (a * ((m : ℝ) : ℂ) ^ (a - 1) * (Real.log (m : ℝ) : ℂ) + ((m : ℝ) : ℂ) ^ (a - 1)) with hT3
    have hdec : fs d s t - fs d s (m : ℝ) - ((t - (m : ℝ) : ℝ) : ℂ) * D
        = ((4 * A0 : ℝ) : ℂ) * T1 - ((4 * S : ℝ) : ℂ) * T2 - ((16 / phiQ : ℝ) : ℂ) * T3
          + (4 * (t : ℂ) ^ a * (Kt : ℂ) - 4 * ((m : ℝ) : ℂ) ^ a * (Kx : ℂ)) := by
      rw [et, ex, hD, hT1, hT2, hT3]; ring
    rw [hdec]
    -- Taylor bounds
    have hT1b : ‖T1‖ ≤ Aa * Aa * (P * X) := by
      have := taylor_cpow a hx1 t ht
      rw [re1] at this
      refine this.trans ?_
      rw [← hX]
      exact mul_le_mul (mul_le_mul na na1 (norm_nonneg _) hAa0)
        (mul_le_mul_of_nonneg_right (h2P _ e1) hX0.le) (mul_nonneg (by positivity) hX0.le)
        (mul_nonneg hAa0 hAa0)
    have hT2b : ‖T2‖ ≤ Aa * Aa * (P * (m : ℝ) ^ (-3 - 4 * s.re)) := by
      have := taylor_cpow (a - 4) hx1 t ht
      rw [re2] at this
      refine this.trans ?_
      exact mul_le_mul (mul_le_mul na4 na5 (norm_nonneg _) hAa0)
        (mul_le_mul_of_nonneg_right (h2P _ e2) (by positivity)) (by positivity)
        (mul_nonneg hAa0 hAa0)
    have hT3b : ‖T3‖ ≤ (Aa * Aa * (1 + Real.log (m : ℝ)) + Aa + Aa) * (P * X) := by
      have := taylor_cpow_log a hx1 t ht
      rw [re1] at this
      refine this.trans ?_
      rw [← hX]
      have f1 : ‖a‖ * ‖a - 1‖ ≤ Aa * Aa := mul_le_mul na na1 (norm_nonneg _) hAa0
      have f2 : ‖a‖ * ‖a - 1‖ * (1 + Real.log (m : ℝ)) ≤ Aa * Aa * (1 + Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_right f1 (by linarith)
      have f3 : 0 ≤ Aa * Aa * (1 + Real.log (m : ℝ)) + Aa + Aa := by
        have := mul_nonneg (mul_nonneg hAa0 hAa0) (by linarith : (0:ℝ) ≤ 1 + Real.log (m : ℝ))
        linarith
      exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right (h2P _ e1) hX0.le)
        (mul_nonneg (by positivity) hX0.le) f3
    have hta : ‖(t : ℂ) ^ a‖ ≤ P * (m : ℝ) ^ (3 - 4 * s.re) := by
      have := norm_cpow_le a hx1 ht
      rw [re3] at this
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (h2P _ e3) (by positivity)
    have hxa : ‖((m : ℝ) : ℂ) ^ a‖ ≤ P * (m : ℝ) ^ (3 - 4 * s.re) := by
      have := norm_cpow_le a hx1 (t := (m : ℝ)) ⟨le_rfl, by linarith⟩
      rw [re3] at this
      refine this.trans ?_
      exact mul_le_mul_of_nonneg_right (h2P _ e3) (by positivity)
    -- exponent bookkeeping
    have hx4 : (m : ℝ) ^ 4 * (m : ℝ) ^ (-3 - 4 * s.re) = X := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_add hx0]; congr 1; push_cast; ring
    have hx3 : (m : ℝ) ^ (3 - 4 * s.re) / (m : ℝ) ^ 2 = X := by
      rw [hX, ← Real.rpow_natCast, ← Real.rpow_sub hx0]; congr 1; push_cast; ring
    have hsq1 : 1 ≤ (1 + Real.log (m : ℝ)) ^ 2 := by nlinarith
    have hsq2 : 1 + Real.log (m : ℝ) ≤ (1 + Real.log (m : ℝ)) ^ 2 := by nlinarith
    -- the four pieces
    have p1 : ‖((4 * A0 : ℝ) : ℂ) * T1‖ ≤ 4 * (32 + |cR d|) * Aa ^ 2 * Q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      calc 4 * |A0| * ‖T1‖ ≤ 4 * ((32 + |cR d|) * (1 + Real.log (m : ℝ)) ^ 2) * (Aa * Aa * (P * X)) := by
            gcongr
        _ = 4 * (32 + |cR d|) * Aa ^ 2 * Q := by rw [hQ]; ring
    have p2 : ‖((4 * S : ℝ) : ℂ) * T2‖ ≤ 32 * Aa ^ 2 * Q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      calc 4 * S * ‖T2‖ ≤ 4 * (8 * (m : ℝ) ^ 4 * Real.log (m : ℝ)) * (Aa * Aa * (P * (m : ℝ) ^ (-3 - 4 * s.re))) :=
            mul_le_mul (by linarith) hT2b (norm_nonneg _)
              (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hL0))
        _ = 32 * Aa ^ 2 * (Real.log (m : ℝ) * P * ((m : ℝ) ^ 4 * (m : ℝ) ^ (-3 - 4 * s.re))) := by ring
        _ = 32 * Aa ^ 2 * (Real.log (m : ℝ) * P * X) := by rw [hx4]
        _ ≤ 32 * Aa ^ 2 * Q := by
            rw [hQ]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)) hX0.le) (by positivity)
    have p3 : ‖((16 / phiQ : ℝ) : ℂ) * T3‖ ≤ 16 * (Aa ^ 2 + 2 * Aa) * Q := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
      have h16 : 16 / phiQ ≤ 16 := div_le_self (by norm_num) hφ1
      calc 16 / phiQ * ‖T3‖ ≤ 16 * ((Aa * Aa * (1 + Real.log (m : ℝ)) + Aa + Aa) * (P * X)) :=
            mul_le_mul h16 hT3b (norm_nonneg _) (by norm_num)
        _ ≤ 16 * ((Aa * Aa * (1 + Real.log (m : ℝ)) ^ 2 + Aa * (1 + Real.log (m : ℝ)) ^ 2
              + Aa * (1 + Real.log (m : ℝ)) ^ 2) * (P * X)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_
              (mul_nonneg (by linarith) hX0.le)) (by norm_num)
            nlinarith [mul_le_mul_of_nonneg_left hsq2 (mul_nonneg hAa0 hAa0),
              mul_le_mul_of_nonneg_left hsq1 hAa0]
        _ = 16 * (Aa ^ 2 + 2 * Aa) * Q := by rw [hQ]; ring
    have pK : ∀ y : ℝ, ∀ K : ℝ, ‖(y : ℂ) ^ a‖ ≤ P * (m : ℝ) ^ (3 - 4 * s.re) →
        |K| ≤ 1800 * (1 + Real.log (m : ℝ)) / (m : ℝ) ^ 2 → ‖4 * (y : ℂ) ^ a * (K : ℂ)‖ ≤ 7200 * Q := by
      intro y K hy hK
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h4 : ‖(4 : ℂ)‖ = 4 := by simp
      rw [h4]
      calc 4 * ‖(y : ℂ) ^ a‖ * |K| ≤ 4 * (P * (m : ℝ) ^ (3 - 4 * s.re)) *
            (1800 * (1 + Real.log (m : ℝ)) / (m : ℝ) ^ 2) :=
              mul_le_mul (by linarith) hK (abs_nonneg _)
                (mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity)))
        _ = 7200 * (1 + Real.log (m : ℝ)) * P * ((m : ℝ) ^ (3 - 4 * s.re) / (m : ℝ) ^ 2) := by ring
        _ = 7200 * (1 + Real.log (m : ℝ)) * P * X := by rw [hx3]
        _ ≤ 7200 * Q := by
            rw [hQ]
            have : 7200 * (1 + Real.log (m : ℝ)) * P * X = 7200 * ((1 + Real.log (m : ℝ)) * P * X) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hsq2 (by linarith)) hX0.le) (by norm_num)
    have pKt := pK t Kt hta hKtb
    have pKx := pK (m : ℝ) Kx hxa hKxb
    calc _ ≤ ‖((4 * A0 : ℝ) : ℂ) * T1‖ + ‖((4 * S : ℝ) : ℂ) * T2‖ + ‖((16 / phiQ : ℝ) : ℂ) * T3‖
          + (‖4 * (t : ℂ) ^ a * (Kt : ℂ)‖ + ‖4 * ((m : ℝ) : ℂ) ^ a * (Kx : ℂ)‖) := norm5 _ _ _ _ _
      _ ≤ (4 * (32 + |cR d|) * Aa ^ 2 + 32 * Aa ^ 2 + 16 * (Aa ^ 2 + 2 * Aa) + 14400) * Q := by
          linarith [p1, p2, p3, pKt, pKx]
  have := trap_bound (fs_intervalIntegrable d s hx1) key
  refine this.trans (le_of_eq ?_)
  rw [hQ, hP, hX, hAa]
  unfold Cst
  ring

/-! ## Part E: summation, holomorphy and the identity -/

lemma norm_E_le (j : ℕ) (s : ℂ) {B : ℝ} (hB : ‖s‖ ≤ B) :
    ‖E d j s‖ ≤ Cst d B * (1 + Real.log ((j : ℝ) + 1)) ^ 2 * ((j : ℝ) + 1) ^ (1 - 4 * s.re) := by
  have := trap_error_bound d (m := j + 1) (by omega) s hB
  push_cast at this
  unfold E Iint
  exact this

/-- The function `G(s) = ∑_j E_j(s) − 2R(1)`. -/
noncomputable def G (s : ℂ) : ℂ := (∑' j, E d j s) - 2 * (R d 1 : ℂ)

lemma G_differentiableOn : DifferentiableOn ℂ (G d) {s : ℂ | 1 / 2 < s.re} := by
  intro s0 hs0
  simp only [Set.mem_setOf_eq] at hs0
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : ℝ, σ0 = (1 / 2 + s0.re) / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖s0‖ + 1 := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  set U : Set ℂ := {s : ℂ | σ0 < s.re} ∩ Metric.ball 0 B with hUdef
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hs0U : s0 ∈ U := ⟨by simp only [Set.mem_setOf_eq]; linarith,
    by rw [Metric.mem_ball, dist_zero_right, hB]; linarith⟩
  have hdiff : DifferentiableOn ℂ (fun s => ∑' j, E d j s) U := by
    refine differentiableOn_tsum_of_summable_norm
      (u := fun j : ℕ => Cst d B * ((1 + Real.log ((j : ℝ) + 1)) ^ 2 *
        ((j : ℝ) + 1) ^ (-1 - (4 * σ0 - 2)))) ?_ (fun j => (differentiable_E d j).differentiableOn) hU ?_
    · exact (summable_log_sq_rpow (by linarith)).mul_left _
    · intro j w hw
      have hwB : ‖w‖ ≤ B := by
        have := hw.2; rw [Metric.mem_ball, dist_zero_right] at this; exact this.le
      refine (norm_E_le d j w hwB).trans ?_
      rw [mul_assoc]
      have hC := Cst_nonneg d hB0
      have hw1 : σ0 < w.re := hw.1
      have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [j.cast_nonneg (α := ℝ)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)) (by positivity)) hC
  have h1 := hdiff.differentiableAt (hU.mem_nhds hs0U)
  exact (h1.sub_const (2 * (R d 1 : ℂ))).differentiableWithinAt

lemma summable_E {s : ℂ} (hs : 1 < s.re) : Summable (fun j => E d j s) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => Cst d ‖s‖ * ((1 + Real.log ((j : ℝ) + 1)) ^ 2 *
        ((j : ℝ) + 1) ^ (-1 - (4 * s.re - 2)))) ((summable_log_sq_rpow (by linarith)).mul_left _) ?_
  intro j
  refine (norm_E_le d j s le_rfl).trans (le_of_eq ?_)
  rw [show (-1 - (4 * s.re - 2)) = 1 - 4 * s.re by ring]; ring

lemma summable_fs {s : ℂ} (hs : 1 < s.re) : Summable (fun j : ℕ => fs d s ((j : ℝ) + 1)) := by
  refine Summable.of_norm_bounded (g := fun j : ℕ => 64 * CR d * ((1 + Real.log ((j : ℝ) + 1)) ^ 2 *
        ((j : ℝ) + 1) ^ (-1 - (4 * s.re - 4)))) ((summable_log_sq_rpow (by linarith)).mul_left _) ?_
  intro j
  refine (norm_fs_le d s (t := (j : ℝ) + 1) (by linarith [j.cast_nonneg (α := ℝ)])).trans (le_of_eq ?_)
  rw [show (-1 - (4 * s.re - 4)) = 3 - 4 * s.re by ring]; ring

lemma integrableOn_fs {s : ℂ} (hs : 1 < s.re) : IntegrableOn (fs d s) (Ioi 1) := by
  have hε : 0 < s.re - 1 := by linarith
  have hint : IntegrableOn (fun t : ℝ => 64 * CR d * (1 + 1 / (s.re - 1)) ^ 2 * t ^ (1 - 2 * s.re))
      (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  refine Integrable.mono' hint (measurable_fs d s).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with t ht
  have ht1 : 1 ≤ t := le_of_lt ht
  refine (norm_fs_le d s ht1).trans ?_
  have h1 := one_add_log_sq_le ht1 hε
  have hC := CR_nonneg d
  calc 64 * CR d * (1 + Real.log t) ^ 2 * t ^ (3 - 4 * s.re)
      ≤ 64 * CR d * ((1 + 1 / (s.re - 1)) ^ 2 * t ^ (2 * (s.re - 1))) * t ^ (3 - 4 * s.re) := by
        gcongr
    _ = 64 * CR d * (1 + 1 / (s.re - 1)) ^ 2 * (t ^ (2 * (s.re - 1)) * t ^ (3 - 4 * s.re)) := by ring
    _ = 64 * CR d * (1 + 1 / (s.re - 1)) ^ 2 * t ^ (1 - 2 * s.re) := by
        rw [← Real.rpow_add (by linarith)]; ring_nf

lemma tsum_Iint {s : ℂ} (hs : 1 < s.re) (hsum : Summable (fun j => Iint d j s)) :
    ∑' j, Iint d j s = ∫ t in Ioi (1 : ℝ), fs d s t := by
  have h1 : Tendsto (fun n : ℕ => ∑ j ∈ Finset.range n, Iint d j s) atTop
      (𝓝 (∑' j, Iint d j s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => ∫ t in (1 : ℝ)..((n : ℝ) + 1), fs d s t) atTop
      (𝓝 (∫ t in Ioi (1 : ℝ), fs d s t)) :=
    intervalIntegral_tendsto_integral_Ioi 1 (integrableOn_fs d hs)
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h3 : (fun n : ℕ => ∑ j ∈ Finset.range n, Iint d j s)
      = fun n : ℕ => ∫ t in (1 : ℝ)..((n : ℝ) + 1), fs d s t := by
    funext n
    have e : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 := fun k => by push_cast; ring
    have := intervalIntegral.sum_integral_adjacent_intervals (f := fs d s) (μ := volume)
      (a := fun k : ℕ => (k : ℝ) + 1) (n := n) (fun k _ => by
        show IntervalIntegrable (fs d s) volume ((k : ℝ) + 1) (((k + 1 : ℕ) : ℝ) + 1)
        rw [e]
        exact fs_intervalIntegrable d s (by linarith [k.cast_nonneg (α := ℝ)]))
    simp only [Nat.cast_zero, zero_add] at this
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    unfold Iint
    rw [e]
  rw [h3] at h1
  exact tendsto_nhds_unique h1 h2

lemma cpow_ofReal_exp {x : ℝ} (hx : 0 < x) (z : ℂ) : (x : ℂ) ^ z = exp ((Real.log x : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ofReal_log hx.le]

/-- The substitution `y = t⁴`. -/
lemma integral_subst (s : ℂ) :
    (∫ y in Ioi (1 : ℝ), (R d y : ℂ) * (y : ℂ) ^ (-s)) = ∫ t in Ioi (1 : ℝ), fs d s t := by
  set g : ℝ → ℂ := Set.indicator (Ioi 1) (fun y => (R d y : ℂ) * (y : ℂ) ^ (-s)) with hg
  have h := integral_comp_rpow_Ioi_of_pos (g := g) (p := 4) (by norm_num)
  have rhs : ∫ y in Ioi (0 : ℝ), g y = ∫ y in Ioi (1 : ℝ), (R d y : ℂ) * (y : ℂ) ^ (-s) := by
    rw [hg, setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, sup_of_le_right zero_le_one]
  have e : EqOn (fun x : ℝ => ((4 : ℝ) * x ^ ((4 : ℝ) - 1)) • g (x ^ (4 : ℝ)))
      (Set.indicator (Ioi 1) (fs d s)) (Ioi 0) := by
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h4 : x ^ (4 : ℝ) = x ^ (4 : ℕ) := by exact_mod_cast Real.rpow_natCast x 4
    have h3 : x ^ ((4 : ℝ) - 1) = x ^ (3 : ℕ) := by
      rw [show (4 : ℝ) - 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    show ((4 : ℝ) * x ^ ((4 : ℝ) - 1)) • g (x ^ (4 : ℝ)) = _
    rw [h4, h3]
    by_cases hx1 : 1 < x
    · have : 1 < x ^ 4 := one_lt_pow₀ hx1 (by norm_num)
      try rw [hg]
      rw [Set.indicator_of_mem (show x ^ 4 ∈ Ioi (1 : ℝ) from this),
        Set.indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1)]
      simp only [fs, Complex.real_smul]
      rw [cpow_ofReal_exp (pow_pos hx0 4), cpow_ofReal_exp hx0, Real.log_pow]
      have e3 : ((x ^ 3 : ℝ) : ℂ) = exp ((Real.log x : ℂ) * 3) := by
        rw [← cpow_ofReal_exp hx0]
        push_cast
        exact_mod_cast (cpow_natCast (x : ℂ) 3).symm
      push_cast at e3 ⊢
      rw [e3]
      have : exp ((Real.log x : ℂ) * (3 - 4 * s)) = exp ((Real.log x : ℂ) * 3) *
          exp (4 * (Real.log x : ℂ) * -s) := by
        rw [← Complex.exp_add]; ring_nf
      rw [this]; ring
    · have : ¬ 1 < x ^ 4 := by
        intro h1; apply hx1
        by_contra h2; push Not at h2
        have : x ^ 4 ≤ 1 := pow_le_one₀ hx0.le h2
        linarith
      try rw [hg]
      rw [Set.indicator_of_notMem (show x ^ 4 ∉ Ioi (1 : ℝ) from this),
        Set.indicator_of_notMem (show x ∉ Ioi (1 : ℝ) from hx1), smul_zero]
  have h' : ∫ x in Ioi (0 : ℝ), ((4 : ℝ) * x ^ ((4 : ℝ) - 1)) • g (x ^ (4 : ℝ))
      = ∫ x in Ioi (0 : ℝ), Set.indicator (Ioi 1) (fs d s) x := setIntegral_congr_fun measurableSet_Ioi e
  rw [← rhs, ← h, h', setIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi,
    sup_of_le_right zero_le_one]

theorem main :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = (∫ y in Set.Ioi (1 : ℝ), (R d y : ℂ) * (y : ℂ) ^ (-s)) -
          ∑' j : ℕ, 4 * ((j + 1 : ℕ) : ℂ) ^ (3 - 4 * s) * (R d (((j + 1 : ℕ) : ℝ) ^ 4) : ℂ) := by
  refine ⟨G d, G_differentiableOn d, fun s hs => ?_⟩
  have hF : ∀ j : ℕ, 4 * ((j + 1 : ℕ) : ℂ) ^ (3 - 4 * s) * (R d (((j + 1 : ℕ) : ℝ) ^ 4) : ℂ)
      = fs d s ((j : ℝ) + 1) := by
    intro j
    first | (unfold fs; push_cast; ring) | (unfold fs; push_cast) | simp [fs]
  simp_rw [hF]
  rw [integral_subst d s]
  have hfs := summable_fs d hs
  have hfs2 : Summable (fun j : ℕ => fs d s ((j : ℝ) + 1 + 1)) := by
    have := (summable_nat_add_iff 1).mpr hfs
    simpa only [Nat.cast_add, Nat.cast_one] using this
  have hE := summable_E d hs
  have hI : Summable (fun j => Iint d j s) := by
    have : (fun j => Iint d j s)
        = fun j => E d j s + (fs d s ((j : ℝ) + 1) + fs d s ((j : ℝ) + 1 + 1)) / 2 := by
      funext j; unfold E; ring
    rw [this]; exact hE.add ((hfs.add hfs2).div_const 2)
  rw [← tsum_Iint d hs hI]
  have hshift : ∑' j : ℕ, fs d s ((j : ℝ) + 1) = fs d s 1 + ∑' j : ℕ, fs d s ((j : ℝ) + 1 + 1) := by
    rw [hfs.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
  have hEsum : ∑' j, E d j s
      = ∑' j, Iint d j s - (∑' j : ℕ, fs d s ((j : ℝ) + 1) + ∑' j : ℕ, fs d s ((j : ℝ) + 1 + 1)) / 2 := by
    simp only [E]
    rw [hI.tsum_sub ((hfs.add hfs2).div_const 2), tsum_div_const, hfs.tsum_add hfs2]
  have hfs1 : fs d s 1 = 4 * (R d 1 : ℂ) := by simp [fs]
  unfold G
  rw [hEsum, hshift, hfs1]
  ring

end HoltzRH.Quad

theorem solution (d : Nat.Primes) (hd : (d : ℕ) % HoltzRH.Q = 9239) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {s : ℂ | 1 / 2 < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        G s = (∫ y in Set.Ioi (1 : ℝ), (HoltzRH.R d y : ℂ) * (y : ℂ) ^ (-s)) -
          ∑' j : ℕ, 4 * ((j + 1 : ℕ) : ℂ) ^ (3 - 4 * s) *
            (HoltzRH.R d (((j + 1 : ℕ) : ℝ) ^ 4) : ℂ) :=
  HoltzRH.Quad.main d
