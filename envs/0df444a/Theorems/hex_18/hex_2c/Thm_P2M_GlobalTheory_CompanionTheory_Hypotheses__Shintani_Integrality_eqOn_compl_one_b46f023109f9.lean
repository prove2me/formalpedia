-- Prove2me | Theorems.hex_18.hex_2c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_eqOn_compl_one_b46f023109f9
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_eqOn_compl_one_b46f023109f9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:16.404806+00:00
-- url     : https://prove2.me/theorems/182ccac9-e3f9-5ee8-bc76-a2ac2e431a93
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality eq On compl one b46f023109f9: P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality eq On compl one b46f023109f9
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality eq On compl one b46f023109f9 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Integrality eq On compl one b46f023109f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassPartialZetaIntegrality.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RayClassPartialZetaIntegrality.lean#L17-L26

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_2d.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationAlt
import Definitions.hex_23.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifference
import Definitions.hex_40.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZetaSpecialValueDenominatorBoundStatement
import Definitions.hex_30.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RayClassPartialZetaIntegrality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Integrality

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_eqOn_compl_one_b46f023109f9 {H R : ℂ → ℂ} (hH : DifferentiableOn ℂ H {1}ᶜ) (hR : DifferentiableOn ℂ R {1}ᶜ)
    (h : ∀ s : ℂ, 1 < s.re → H s = R s) : Set.EqOn H R {1}ᶜ := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Integrality».«eqOn_compl_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Integrality_eqOn_compl_one_b46f023109f9
