-- Prove2me | Theorems.hex_0a.hex_7a.Thm_GlobalTheory_CompanionTheory_TateFunctionalEquationComplex_fourier_scaled_swap
-- name    : GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.fourier_scaled_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:57:41.534093+00:00
-- url     : https://prove2.me/theorems/0a7afca3-0c0b-5aa5-a08f-ca152d8d019f
-- title:
--   Tate Functional Equation Complex: fourier scaled swap
-- statement:
--   The Tate Functional Equation Complex construction uses the fourier scaled swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L53-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TateIntegralAbsoluteBound.lean#L53-L80

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
import Definitions.hex_3d.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralAbsoluteBound
import Theorems.hex_df.hex_94.Thm_GlobalTheory_CompanionTheory_TateR_fourier_scaled_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open scoped FourierTransform
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateFunctionalEquationComplex

theorem GlobalTheory.CompanionTheory.TateFunctionalEquationComplex.fourier_scaled_swap (f g : ℝ → ℂ) (hf : Integrable f) (hg : Integrable g) (t : ℝ) :
    ∫ x : ℝ, g x * 𝓕 f (t * x) = ∫ x : ℝ, f x * 𝓕 g (t * x) := by sorry
