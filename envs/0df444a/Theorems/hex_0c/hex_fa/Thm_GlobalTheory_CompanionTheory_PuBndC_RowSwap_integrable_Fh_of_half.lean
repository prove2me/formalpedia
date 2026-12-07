-- Prove2me | Theorems.hex_0c.hex_fa.Thm_GlobalTheory_CompanionTheory_PuBndC_RowSwap_integrable_Fh_of_half
-- name    : GlobalTheory.CompanionTheory.PuBndC.RowSwap.integrable_Fh_of_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:29:52.977917+00:00
-- url     : https://prove2.me/theorems/0cfa6c7b-7e27-553e-ab61-4ff06f328dce
-- title:
--   Row Swap: integrable Fh of half
-- statement:
--   The Row Swap construction uses the integrable Fh of half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOfIntegrableOnHalf.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IntegrableOfIntegrableOnHalf.lean#L62-L73

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableFh
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_4a.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableOfIntegrableOnHalf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.PuBndC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PuBndC GlobalTheory.CompanionTheory.PuBndC.RowSwap

theorem GlobalTheory.CompanionTheory.PuBndC.RowSwap.integrable_Fh_of_half : ∀ σ : ℝ, IntegrableOn (Fh σ) {h : M22 | ‖h 1 0‖ ≤ ‖h 0 0‖} → Integrable (Fh σ) := by sorry
