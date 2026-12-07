-- Prove2me | Theorems.hex_1d.hex_c1.Thm_GlobalTheory_CompanionTheory_TateR_chR_mul
-- name    : GlobalTheory.CompanionTheory.TateR.chR_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:08:57.545868+00:00
-- url     : https://prove2.me/theorems/1dc1f76f-72e0-5e29-b250-ba12572b8e5e
-- title:
--   Tate R: ch R mul
-- statement:
--   The Tate R construction uses the ch R mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealTateLocalFactor.lean#L12-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealTateLocalFactor.lean#L12-L37

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_3d.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegralStatement
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_86.hex_26.Def_GroundTheory_GlobalFields_TateThesis_Gaussian
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_0d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealTateLocalFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateR

theorem GlobalTheory.CompanionTheory.TateR.chR_mul (e : Bool) (s : ℂ) (t b : ℝˣ) :
    chR e (1 - s) (t * b) * chR e s b = chR e (1 - s) t * ((|(b : ℝ)| : ℝ) : ℂ) := by sorry
