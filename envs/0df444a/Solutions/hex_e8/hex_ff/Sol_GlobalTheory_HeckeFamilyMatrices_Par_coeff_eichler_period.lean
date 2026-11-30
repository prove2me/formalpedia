-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.Par.coeff_eichler_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:56:37.672707+00:00
-- url     : https://prove2.me/submissions/5637c3a7-3036-47e1-ab6b-dfecc0d5c4fb

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
import Theorems.hex_63.hex_3c.Thm_GlobalTheory_HeckeFamilyMatrices_Par_coeff_eichler
import Theorems.hex_38.hex_63.Thm_GlobalTheory_EichlerChange_coeff_eichler


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par
namespace GlobalTheory.HeckeFamilyMatrices.Par
theorem _root_.solution (w n : ℕ) (hn : 0 < n) (g : ℍ → ℂ) (hper : Function.Periodic (g ∘ ofComplex) (n : ℝ))
    (hhol : MDiff g) (hbdd : IsBoundedAtImInfty g) :
    (eichler w g (((n : ℤ) : ℝ) +ᵥ UpperHalfPlane.I)).coeff w = n * valueAtInfty g := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h0 := qExpansion_coeff_zero hn' (analyticAt_cuspFunction_zero hn' hper hhol hbdd) hper
  rw [qExpansion_coeff_eq_intervalIntegral hn' hper hhol hbdd 0 one_pos] at h0
  rw [coeff_eichler, ← h0]
  have hτ : (((((n : ℤ) : ℝ) +ᵥ UpperHalfPlane.I : ℍ) : ℂ) - Complex.I) = (n : ℝ) := by
    simp
  rw [hτ, intervalIntegral.integral_mul_const]
  have h1 := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1)
    (fun u : ℝ => (g ∘ ofComplex) (Complex.I + u)) (n : ℝ)
  simp only [zero_mul, one_mul, Complex.real_smul, Complex.ofReal_mul] at h1
  rw [mul_comm, h1]
  have hn'' : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← mul_assoc, show (n : ℂ) * (1 / ((n : ℝ) : ℂ)) = 1 from by
    rw [Complex.ofReal_natCast] at hn'' ⊢; field_simp, one_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  have hu : 0 < (Complex.I + (u : ℂ)).im := by simp
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hu, pow_zero, div_one, one_mul]
  congr 1
  ext
  simp [add_comm]
end GlobalTheory.HeckeFamilyMatrices.Par
