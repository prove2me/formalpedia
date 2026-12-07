-- Prove2me | Theorems.hex_17.hex_65.Thm_GlobalTheory_CompanionTheory_RankinSelbergMellinContinuation_differentiableOn_localZeta
-- name    : GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_localZeta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:42.75039+00:00
-- url     : https://prove2.me/theorems/1765b820-627e-5f75-89c4-a1c673e6fcfb
-- title:
--   Rankin Selberg Mellin Continuation: differentiable On local Zeta
-- statement:
--   The Rankin Selberg Mellin Continuation construction uses the differentiable On local Zeta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L350-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergMeromorphicContinuation.lean#L350-L377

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
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergMellinContinuation.differentiableOn_localZeta {f : F → ℂ} (hf : f ∈ schwartzBruhat F) {χ : Fˣ →* ℂˣ}
    (hχ : Continuous χ) (h1 : ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1) :
    DifferentiableOn ℂ (fun s => localZeta f χ (2 * s)) {s | 0 < s.re} := by sorry
