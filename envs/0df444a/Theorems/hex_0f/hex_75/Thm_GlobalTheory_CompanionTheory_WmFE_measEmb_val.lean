-- Prove2me | Theorems.hex_0f.hex_75.Thm_GlobalTheory_CompanionTheory_WmFE_measEmb_val
-- name    : GlobalTheory.CompanionTheory.WmFE.measEmb_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:09:15.181094+00:00
-- url     : https://prove2.me/theorems/0f7553a9-e560-5742-9742-b82ff8055c0a
-- title:
--   Wm FE: meas Emb val
-- statement:
--   The Wm FE construction uses the meas Emb val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L23-L27

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WmFE

theorem GlobalTheory.CompanionTheory.WmFE.measEmb_val : MeasurableEmbedding (Units.val : ℝˣ → ℝ) := by sorry
