-- Prove2me | solution 1 for angCoeff_fbWave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:13.056131+00:00
-- url     : https://prove2.me/submissions/0d537ae7-2bea-4dde-a5a2-1a3fa9f1e73d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_54.hex_61.Thm_fbWave_polar
public import Theorems.hex_06.hex_f1.Thm_integral_exp_int_mul

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (k : ℝ) (n m : ℤ) (ρ : ℝ) :
    angCoeff (fbWave k n) m ρ = if m = n then fbWave k n ρ else 0 := by
  unfold angCoeff
  simp_rw [fbWave_polar]
  have h : ∀ θ : ℝ, cexp (-(m * θ * I)) * (cexp (n * θ * I) * fbWave k n ρ) =
      fbWave k n ρ * cexp (((n - m : ℤ) : ℂ) * θ * I) := by
    intro θ
    rw [mul_left_comm, ← mul_assoc, ← Complex.exp_add, mul_comm]
    congr 1
    push_cast
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, integral_exp_int_mul]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have := Real.pi_pos; exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  by_cases hmn : m = n
  · subst hmn; simp only [sub_self, if_true]; field_simp; push_cast; ring
  · have : n - m ≠ 0 := sub_ne_zero.2 (Ne.symm hmn)
    simp [hmn, this]
