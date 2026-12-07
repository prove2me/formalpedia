-- Prove2me | Theorems.hex_03.hex_97.Thm_GlobalTheory_CompanionTheory_WhitLin_integrable_inner
-- name    : GlobalTheory.CompanionTheory.WhitLin.integrable_inner
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:08.600949+00:00
-- url     : https://prove2.me/theorems/0397e885-6c83-5535-83bb-a1e123a7dd6a
-- title:
--   Whit Lin: integrable inner
-- statement:
--   The Whit Lin construction uses the integrable inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L47-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerLinearity.lean#L47-L59

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2 GodementSectionLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitLin
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.WhitLin.integrable_inner {Φ : (Fin 2 → F) → ℂ} (hΦ : Φ ∈ schwartzBruhat2 F) {ψ : AddChar F Circle}
    (hψ : Continuous ψ) (ν : Measure F) [ν.IsAddHaarMeasure] (h : Fˣ) :
    Integrable (fun x : F => Φ ![(h : F), (h : F) * x] * (ψ (-x) : ℂ)) ν := by sorry
