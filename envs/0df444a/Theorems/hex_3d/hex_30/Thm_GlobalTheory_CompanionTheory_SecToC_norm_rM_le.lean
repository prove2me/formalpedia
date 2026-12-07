-- Prove2me | Theorems.hex_3d.hex_30.Thm_GlobalTheory_CompanionTheory_SecToC_norm_rM_le
-- name    : GlobalTheory.CompanionTheory.SecToC.norm_rM_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:05:21.423+00:00
-- url     : https://prove2.me/theorems/3d30e9f4-d19e-5241-9b87-fc03a5485a39
-- title:
--   Sec To C: norm r M le
-- statement:
--   The Sec To C construction uses the norm r M le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L156-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L156-L170

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.norm_rM_le (m : Matrix (Fin 3) (Fin 3) ℂ) (hm : ∀ i j, ‖m i j‖ ≤ 1) (X : M23) :
    ‖rM m X‖ ≤ 3 * ‖X‖ := by sorry
