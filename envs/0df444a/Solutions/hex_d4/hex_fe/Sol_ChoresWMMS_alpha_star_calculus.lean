-- Prove2me | solution 1 for ChoresWMMS.alpha_star_calculus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:25:53.330922+00:00
-- url     : https://prove2.me/submissions/34156a9e-fff8-4378-98b2-0478afb8d938

import Mathlib

open Real

theorem solution :
    (∀ ρ x : ℝ, 1 < ρ → 1 < x →
      ρ + (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) =
        ρ * (1 + x * (1 + Real.log x) / ((1 + Real.log ρ) * x - 1))) ∧
    (∀ ρ x : ℝ, 1 < ρ → 1 < x →
      HasDerivAt (fun y => y * (1 + Real.log y) / ((1 + Real.log ρ) * y - 1))
        (((1 + Real.log ρ) * x - 2 - Real.log x) / ((1 + Real.log ρ) * x - 1) ^ 2) x) ∧
    (∀ ρ x : ℝ, 1 < ρ → 1 < x → x * (1 + Real.log ρ) = 2 + Real.log x →
      (1 + Real.log (ρ * x / ρ)) / ((1 + Real.log ρ) / ρ - 1 / (ρ * x)) = ρ * x) ∧
    (∀ x : ℝ, 0 < x →
      HasDerivAt (fun y => (1 + y) * Real.exp ((2 + Real.log y) / y - 1))
        ((1 + x) * Real.exp ((2 + Real.log x) / x - 1) * (1 / (1 + x) - (1 + Real.log x) / x ^ 2)) x) ∧
    (∀ x : ℝ, 0 < x →
      (1 / (1 + x) - (1 + Real.log x) / x ^ 2 = 0 ↔ x ^ 2 = (1 + x) * (1 + Real.log x))) := by
  have key : ∀ ρ x : ℝ, 1 < ρ → 1 < x → 0 < (1 + Real.log ρ) * x - 1 := by
    intro ρ x hρ hx
    have := Real.log_pos hρ
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ρ x hρ hx
    have hρ0 : ρ ≠ 0 := by linarith
    have hx0 : x ≠ 0 := by linarith
    have hk := (key ρ x hρ hx).ne'
    have e1 : ρ * x / ρ = x := by field_simp
    have e2 : (1 + Real.log ρ) / ρ - 1 / (ρ * x) = ((1 + Real.log ρ) * x - 1) / (ρ * x) := by
      field_simp
    rw [e1, e2]
    field_simp
  · intro ρ x hρ hx
    have hx0 : x ≠ 0 := by linarith
    have hk := (key ρ x hρ hx).ne'
    have h1 : HasDerivAt (fun y => y * (1 + Real.log y)) (1 * (1 + Real.log x) + x * (0 + x⁻¹)) x :=
      (hasDerivAt_id x).mul ((hasDerivAt_const x (1:ℝ)).add (Real.hasDerivAt_log hx0))
    have h2 : HasDerivAt (fun y => (1 + Real.log ρ) * y - 1) ((1 + Real.log ρ) * 1 - 0) x :=
      ((hasDerivAt_id x).const_mul (1 + Real.log ρ)).sub (hasDerivAt_const x (1:ℝ))
    refine (h1.div h2 hk).congr_deriv ?_
    field_simp
    ring
  · intro ρ x hρ hx hcrit
    have hρ0 : ρ ≠ 0 := by linarith
    have hx0 : x ≠ 0 := by linarith
    have hk := (key ρ x hρ hx).ne'
    have e1 : ρ * x / ρ = x := by field_simp
    have e2 : (1 + Real.log ρ) / ρ - 1 / (ρ * x) = ((1 + Real.log ρ) * x - 1) / (ρ * x) := by
      field_simp
    rw [e1, e2]
    have e3 : (1 + Real.log ρ) * x - 1 = 1 + Real.log x := by linarith
    rw [e3]
    have hl : 0 < 1 + Real.log x := by have := Real.log_pos hx; linarith
    field_simp
  · intro x hx
    have hx0 : x ≠ 0 := hx.ne'
    have hq : HasDerivAt (fun y => (2 + Real.log y) / y - 1)
        (((0 + x⁻¹) * x - (2 + Real.log x) * 1) / x ^ 2 - 0) x :=
      ((((hasDerivAt_const x (2:ℝ)).add (Real.hasDerivAt_log hx0)).div (hasDerivAt_id x) hx0)).sub
        (hasDerivAt_const x (1:ℝ))
    have h := ((hasDerivAt_id' x).const_add (1:ℝ)).mul (hq.exp)
    refine h.congr_deriv ?_
    have h1x : (1 + x) ≠ 0 := by linarith
    field_simp
    ring
  · intro x hx
    have h1x : (1 + x) ≠ 0 := by linarith
    have hx2 : x ^ 2 ≠ 0 := by positivity
    rw [sub_eq_zero, div_eq_div_iff h1x hx2]
    constructor <;> intro h <;> linarith
