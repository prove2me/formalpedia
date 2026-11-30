-- Prove2me | solution 1 for DirichletTransform.norm_invGamma_add_nat_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:03:45.393076+00:00
-- url     : https://prove2.me/submissions/ac6dd057-4e51-4dec-a0ef-77fbab90da30

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma

set_option autoImplicit true
@[expose] public section
open Finset Polynomial
open Complex
public section
noncomputable section
open DirichletTransform
namespace DirichletTransform
theorem _root_.solution {s : ℂ} (hs : 1 ≤ s.re) (n : ℕ) :
    ‖(Gamma (s + n))⁻¹‖ ≤ ‖(Gamma s)⁻¹‖ / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz : s + n ≠ 0 := ne_zero_of_re_pos (by simp only [add_re, natCast_re]; positivity)
    have hnorm : (n + 1 : ℝ) ≤ ‖s + n‖ := by
      have H := re_le_norm (s + n)
      simp only [add_re, natCast_re] at H
      linarith
    have hrec : (Gamma (s + n + 1))⁻¹ = (s + n)⁻¹ * (Gamma (s + n))⁻¹ := by
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s + n)]
      field_simp
    rw [Nat.cast_succ, ← add_assoc, hrec, norm_mul, norm_inv]
    calc
      ‖s + n‖⁻¹ * ‖(Gamma (s + n))⁻¹‖ ≤ (n + 1 : ℝ)⁻¹ * (‖(Gamma s)⁻¹‖ / n.factorial) := by
        exact mul_le_mul (inv_anti₀ (by positivity) hnorm) ih (norm_nonneg _) (by positivity)
      _ = _ := by simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv, mul_inv_rev]; ring
end DirichletTransform
