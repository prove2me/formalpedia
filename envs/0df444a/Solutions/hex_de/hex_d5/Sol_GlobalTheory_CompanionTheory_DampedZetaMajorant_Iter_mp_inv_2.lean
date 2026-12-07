-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.mp_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:52:51.687793+00:00
-- url     : https://prove2.me/submissions/4484e6ae-77ef-408d-b62e-01a6c217d1c2

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
theorem solution (a : Fˣ) (s : ℂ) : mp a⁻¹ s = mp a (-s) := by 
  have ha_ne : modulus (a : F) ≠ 0 := fun h0 => by
    have h1 : modulus (a : F) * modulus (a : F)⁻¹ = 1 := by
      rw [← modulus_mul, mul_inv_cancel₀ a.ne_zero, modulus_one]
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hne : ((modulus (a : F) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr ha_ne)
  have hmp_ne : mp a s ≠ 0 := by
    simp only [mp, Complex.cpow_def_of_ne_zero hne]
    exact Complex.exp_ne_zero _
  have h1 : mp a⁻¹ s * mp a s = 1 := by
    simp only [mp]
    rw [← Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _),
      ← Complex.ofReal_mul, ← NNReal.coe_mul, ← modulus_mul, Units.inv_mul, modulus_one]
    simp
  have h2 : mp a (-s) * mp a s = 1 := by
    simp only [mp, ← Complex.cpow_add _ _ hne, neg_add_cancel, Complex.cpow_zero]
  exact mul_right_cancel₀ hmp_ne (h1.trans h2.symm)
