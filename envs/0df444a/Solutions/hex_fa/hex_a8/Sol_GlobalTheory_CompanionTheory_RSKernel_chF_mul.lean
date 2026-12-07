-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSKernel.chF_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:54:53.610789+00:00
-- url     : https://prove2.me/submissions/3f9458f0-0f48-4637-a59d-dd929e6713dc

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_62.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOfTrivialInteger
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_81.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFunctionalEquationOfTwoVariable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (c : Fˣ →* ℂˣ) (s : ℂ) (a b : F) : chF c s (a * b) = chF c s a * chF c s b := by 
  by_cases ha : a = 0
  · simp [chF, ha]
  · by_cases hb : b = 0
    · simp [chF, hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      have hu : Units.mk0 (a * b) hab = Units.mk0 a ha * Units.mk0 b hb := by ext; simp
      simp only [chF, ha, hb, hab, dif_neg, not_false_eq_true, hu, map_mul, Units.val_mul, mp,
        Units.val_mk0, modulus_mul, NNReal.coe_mul, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)]
      ring
