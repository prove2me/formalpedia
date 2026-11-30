-- Prove2me | solution 1 for Complex.regIncompleteMellin_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:13:47.299199+00:00
-- url     : https://prove2.me/submissions/0886a314-0b98-4bdf-961d-35214c1fd2f8

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Theorems.hex_16.hex_56.Thm_Complex_integral_Icc_cpow
public import Theorems.hex_a2.hex_36.Thm_Complex_one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {α : ℂ} {a : ℝ} (hα : 0 < α.re) (ha : 0 < a) (k : ℕ) :
    regIncompleteMellin α a (fun t => (t : ℂ) ^ k) =
      (a : ℂ) ^ (α + k) * (ascPochhammer ℂ k).eval α * (Gamma (α + k + 1))⁻¹ := by
  have hαk : 0 < (α + k).re := by
    simp only [add_re, natCast_re]
    exact add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k)
  have hfun : (fun t : ℝ => (t : ℂ) ^ (α - 1) * (t : ℂ) ^ k) =ᵐ[volume.restrict (Icc 0 a)]
      fun t : ℝ => (t : ℂ) ^ (α + k - 1) := by
    have ht0 : ∀ᵐ t ∂volume.restrict (Icc 0 a), t ≠ 0 :=
      ae_restrict_of_ae (by simp [ae_iff, measure_singleton (0 : ℝ)])
    filter_upwards [ht0] with t ht0
    have hne : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht0
    rw [← cpow_natCast, ← cpow_add _ _ hne]
    congr 1
    ring
  unfold regIncompleteMellin
  rw [integral_congr_ae hfun, integral_Icc_cpow hαk ha]
  have hne : α + k ≠ 0 := ne_zero_of_re_pos hαk
  have hΓid : Gamma (α + k + 1) = (α + k) * Gamma (α + k) := Gamma_add_one _ hne
  have hrec := one_div_Gamma_eq_ascPochhammer_mul_one_div_Gamma_add_nat α k
  have hinv : (Gamma (α + k))⁻¹ * (α + k)⁻¹ = (Gamma (α + k + 1))⁻¹ := by
    rw [hΓid, mul_inv, mul_comm]
  rw [hrec, div_eq_mul_inv]
  grind
end Complex
