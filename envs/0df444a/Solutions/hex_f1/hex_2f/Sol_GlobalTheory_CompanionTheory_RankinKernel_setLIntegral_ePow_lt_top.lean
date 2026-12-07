-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinKernel.setLIntegral_ePow_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:24.662293+00:00
-- url     : https://prove2.me/submissions/f8c039ea-5aef-4b15-bf5b-cb4e897ce49b

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
import Theorems.hex_29.hex_96.Thm_GlobalTheory_CompanionTheory_RankinKernel_setLIntegral_ePow_haar_lt_top
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinKernel
theorem _root_.solution (ψ : AddChar F Circle) {a : ℝ} (ha : -1 < a) (n : ℤ) :
    ∫⁻ t in (valBall F n : Set F), ePow a t ∂selfDualMeasure ψ < ∞ := by
  rw [selfDualMeasure, Measure.restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (setLIntegral_ePow_haar_lt_top ha n)
end GlobalTheory.CompanionTheory.RankinKernel
