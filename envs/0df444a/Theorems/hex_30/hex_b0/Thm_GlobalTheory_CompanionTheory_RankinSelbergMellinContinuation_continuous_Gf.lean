-- Prove2me | Theorems.hex_30.hex_b0.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_continuous_Gf
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_Gf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:43.822486+00:00
-- url     : https://prove2.me/theorems/30b024e8-4b82-5a0c-ad49-c896b702a0f7
-- title:
--   Rankin Selberg Mellin Continuation: continuous Gf
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the continuous Gf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L272-L277
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L272-L277

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c1.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergMeromorphicContinuation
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
open GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ENNReal ComplexConjugate
open Ad3
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.continuous_Gf {W W' : GL (Fin 2) F → ℂ} (hW : IsLocallyConstant W)
    (hW' : IsLocallyConstant W') {c : Fˣ →* ℂˣ} (hc : Continuous c) (κ : GL (Fin 2) F) :
    Continuous (Gf W W' c κ) := by sorry
