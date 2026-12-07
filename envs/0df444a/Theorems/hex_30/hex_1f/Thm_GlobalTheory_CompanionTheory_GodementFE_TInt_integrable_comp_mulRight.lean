-- Prove2me | Theorems.hex_30.hex_1f.Thm_GlobalTheory_CompanionTheory_GodementFE_TInt_integrable_comp_mulRight
-- name    : GlobalTheory.CompanionTheory.GodementFE.TInt.integrable_comp_mulRight
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:16.53826+00:00
-- url     : https://prove2.me/theorems/301f7b45-8262-56b3-98bc-fa7d56ebc9f5
-- title:
--   TInt: integrable comp mul Right
-- statement:
--   The TInt construction uses the integrable comp mul Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L38-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegralDecayProductLeRatioPow.lean#L38-L55

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_5b.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.TInt

theorem GlobalTheory.CompanionTheory.GodementFE.TInt.integrable_comp_mulRight (H : ℂ → ℝ) (hH : Integrable H) (D : ℂ) (hD : D ≠ 0) :
    Integrable fun t : ℂ => H (t * D) := by sorry
