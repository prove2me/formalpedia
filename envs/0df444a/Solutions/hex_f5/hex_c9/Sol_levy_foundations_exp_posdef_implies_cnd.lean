-- Prove2me | solution 1 for levy_foundations_exp_posdef_implies_cnd
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:25:07.02729+00:00
-- url     : https://prove2.me/submissions/bfe1b957-a513-4315-9515-3e1420b934d8

import Definitions.hex_12.hex_5c.Def_levy_foundations_isPositiveDefinite
import Definitions.hex_26.hex_67.Def_LeanLevy_Levy_LevyKhintchineProof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
open Filter Finset ComplexConjugate
open scoped Topology ComplexOrder

theorem solution
    (ψ : ℝ → ℂ)
    (hpd : ∀ t : ℝ, 0 ≤ t →
      LevyFoundations.isPositiveDefinite
        (fun ξ : ℝ => Complex.exp ((t : ℂ) * ψ ξ))) :
    ProbabilityTheory.IsConditionallyNegativeDefinite ψ := by
  intro n ξ c hc
  let F : ℂ → ℂ := fun t =>
    ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * Complex.exp (t * ψ (ξ i - ξ j))
  let S : ℂ := ∑ i, ∑ j, starRingEnd ℂ (c i) * c j * ψ (ξ i - ξ j)
  have hF0 : F 0 = 0 := by
    simp only [F, zero_mul, Complex.exp_zero, mul_one, ← Finset.mul_sum, hc,
      mul_zero, Finset.sum_const_zero]
  have hd : HasDerivAt F S 0 := by
    dsimp [F, S]
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    simpa using ((((hasDerivAt_id (0 : ℂ)).mul_const (ψ (ξ i - ξ j))).cexp).const_mul
      (starRingEnd ℂ (c i) * c j))
  have hdR : HasDerivAt (fun t : ℝ => (F t).re) S.re 0 := hd.real_of_complex
  have hlim := hdR.tendsto_slope_zero_right
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hpos : 0 ≤ (F (t : ℂ)).re := by
    simpa only [F] using (Complex.nonneg_iff.mp (hpd t (le_of_lt ht) n ξ c)).1
  simpa only [zero_add, Complex.ofReal_zero, hF0, Complex.zero_re, sub_zero,
    smul_eq_mul] using mul_nonneg (inv_nonneg.mpr (le_of_lt ht)) hpos

