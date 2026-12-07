-- Prove2me | Theorems.hex_33.hex_ac.Thm_GlobalTheory_CompanionTheory_GodementFE_wt_vol
-- name    : GlobalTheory.CompanionTheory.GodementFE.wt_vol
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:34.617366+00:00
-- url     : https://prove2.me/theorems/33acf5b0-3c3e-5bce-9135-ad238437d86a
-- title:
--   Godement FE: wt vol
-- statement:
--   The Godement FE construction uses the wt vol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L253-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableMulCIff.lean#L253-L306

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.wt_vol (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    Integrable fun z : ℂ => ‖z‖ ^ (2 * σ - 2) * dd z := by sorry
