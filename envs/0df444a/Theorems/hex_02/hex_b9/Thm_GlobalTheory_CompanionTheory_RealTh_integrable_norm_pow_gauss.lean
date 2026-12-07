-- Prove2me | Theorems.hex_02.hex_b9.Thm_GlobalTheory_CompanionTheory_RealTh_integrable_norm_pow_gauss
-- name    : GlobalTheory.CompanionTheory.RealTh.integrable_norm_pow_gauss
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:57.822489+00:00
-- url     : https://prove2.me/theorems/02b97e4d-d779-54c7-b7dd-46b7066c31ec
-- title:
--   Real Th: integrable norm pow gauss
-- statement:
--   The Real Th construction uses the integrable norm pow gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L30-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean#L30-L49

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealTh

theorem GlobalTheory.CompanionTheory.RealTh.integrable_norm_pow_gauss {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun u : ℂ => ‖u‖ ^ k * Real.exp (-α * ‖u‖ ^ 2)) := by sorry
