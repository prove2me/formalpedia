-- Prove2me | solution 1 for GlobalTheory.T.finite_place_cutoff_continuous_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:52:21.114835+00:00
-- url     : https://prove2.me/submissions/0f39261f-0a5c-48d7-8c8d-511e6d60c7fb

import Mathlib
import Definitions.hex_b1.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceCutoffContinuousCompactSupport
import Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
import Definitions.hex_e0.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureAdelicFunctionFormulaStatement
import Definitions.hex_4c.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundedDenominatorsCompactIdeleSetStatement
import Definitions.hex_e0.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinitePlaceCutoffContinuousCompactSupportStatement
import Theorems.hex_b7.hex_0f.Thm_GlobalTheory_CompanionTheory_BasePsi_Test_psiA_isTest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global PositivityTheory.Rg.Base1 GlobalTheory.CompanionTheory.BasePsi
open scoped ENNReal NNReal Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
    (g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ) (a : (AF F)ˣ), (∀ v ∈ S, Continuous (g v) ∧ HasCompactSupport (g v)) →
    ∀ v : HeightOneSpectrum (𝓞 F), Continuous (psiA S g a v) ∧ HasCompactSupport (psiA S g a v) := by
  first | exact @GlobalTheory.CompanionTheory.BasePsi.Test.psiA_isTest | exact GlobalTheory.CompanionTheory.BasePsi.Test.psiA_isTest | (intros; apply GlobalTheory.CompanionTheory.BasePsi.Test.psiA_isTest <;> assumption)
end _root_.GlobalTheory.T
