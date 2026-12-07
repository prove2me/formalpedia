-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.RealGamma.lR_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:53:14.667065+00:00
-- url     : https://prove2.me/submissions/121a06ba-923a-4504-97b6-e74a763c9770

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_60.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg GlobalTheory.CompanionTheory.RankinSelberg.RealGamma
theorem solution {k : ℕ} (hk : 1 ≤ k) (δ : Bool) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (Ad3.lR k δ) s := by 
  have hdiffC : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Complex.Gammaℂ z := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) * (2 * Real.pi : ℂ) ^ (-w) * Complex.Gamma w) z := by
      refine DifferentiableAt.mul (DifferentiableAt.const_mul ?_ _) (Complex.differentiableAt_Gamma z ?_)
      · exact DifferentiableAt.const_cpow differentiableAt_id.neg (Or.inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
      · intro m hm
        have hre : z.re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (Complex.Gammaℂ_def w).symm)
  have hdiffR : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Complex.Gammaℝ z := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (Real.pi : ℂ) ^ (-w / 2) * Complex.Gamma (w / 2)) z := by
      refine DifferentiableAt.mul ?_ ((Complex.differentiableAt_Gamma (z / 2) ?_).comp z (differentiableAt_id.div_const 2))
      · exact DifferentiableAt.const_cpow (differentiableAt_id.neg.div_const 2) (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      · intro m hm
        have hre : (z / 2).re = -(m : ℝ) := by simpa using congrArg Complex.re hm
        simp only [Complex.div_ofNat_re] at hre
        linarith [Nat.cast_nonneg (α := ℝ) m]
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => (Complex.Gammaℝ_def w).symm)
  have hs1 : 0 < (s + k - 1).re := by
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.one_re]
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hs2 : 0 < (s + if δ then (0 : ℂ) else 1).re := by
    cases δ <;> simp <;> linarith
  exact ((hdiffC _ hs1).comp s ((differentiableAt_id.add (differentiableAt_const _)).sub (differentiableAt_const _))).mul
    ((hdiffR _ hs2).comp s (differentiableAt_id.add (differentiableAt_const _)))
