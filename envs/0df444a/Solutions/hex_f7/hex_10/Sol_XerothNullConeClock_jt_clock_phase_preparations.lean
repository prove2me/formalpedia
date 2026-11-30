-- Prove2me | solution 1 for XerothNullConeClock.jt_clock_phase_preparations
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T23:43:03.375409+00:00
-- url     : https://prove2.me/submissions/ed31288a-c99c-48db-9878-daa6adcf1647

import Mathlib

open MeasureTheory Set Complex AddCircle
open scoped Interval ComplexConjugate

theorem solution
    (a b : ℝ) (h : ℝ → ℂ) (F : ℝ → ℝ)
    (hh : Continuous h) (ha : F a = 0) (hb : F b = 1)
    (hF : ∀ x ∈ uIcc a b, HasDerivAt F (‖h x‖ ^ 2) x) :
    (∀ n : ℤ, ∀ x : ℝ, ‖h x * fourier n (F x : AddCircle (1 : ℝ))‖ = ‖h x‖) ∧
    (∀ m n : ℤ, (∫ x in a..b, conj (h x * fourier m (F x : AddCircle (1 : ℝ))) *
      (h x * fourier n (F x : AddCircle (1 : ℝ)))) = (if m = n then (1 : ℂ) else 0)) := by
  constructor
  · intro n x
    rw [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
  · intro m n
    let g : ℝ → ℂ := fun y => fourier (n-m) (y : AddCircle (1 : ℝ))
    have hg : Continuous g := (map_continuous (fourier (n-m))).comp (AddCircle.continuous_mk' _)
    have reduce : (∫ x in a..b, conj (h x * fourier m (F x : AddCircle (1 : ℝ))) *
        (h x * fourier n (F x : AddCircle (1 : ℝ)))) =
        ∫ x in a..b, (‖h x‖ ^ 2 : ℝ) • (g ∘ F) x := by
      apply intervalIntegral.integral_congr
      intro x _
      change conj (h x * _) * (h x * _) = (‖h x‖ ^ 2 : ℝ) • fourier (n-m) _
      rw [map_mul, sub_eq_add_neg, fourier_add, fourier_neg, Complex.real_smul,
        Complex.ofReal_pow, ← Complex.conj_mul']
      ring
    rw [reduce]
    rw [intervalIntegral.integral_deriv_smul_comp hF ((hh.norm.pow 2).continuousOn) hg, ha, hb]
    by_cases heq : m = n
    · subst n
      simp [g]
    · rw [if_neg heq]
      have hk : m - n ≠ 0 := sub_ne_zero.mpr heq
      have deriv := has_antideriv_at_fourier_neg (T := (1 : ℝ))
        (⟨by norm_num⟩ : Fact (0 < (1 : ℝ))) hk
      have ident : -(m-n) = n-m := by ring
      simp only [ident] at deriv
      have val := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y (_ : y ∈ uIcc (0:ℝ) 1) => deriv y) (hg.intervalIntegrable _ _)
      simpa [g, AddCircle.coe_period] using val

#print axioms solution
