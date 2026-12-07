-- Prove2me | Theorems.hex_1e.hex_0d.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_partial_fourier_eventually_zero
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.partial_fourier_eventually_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:39.995426+00:00
-- url     : https://prove2.me/theorems/1e0d6bcb-be5a-5fe6-8cbe-c3bf19c4b95d
-- title:
--   Rankin Selberg Torus Integrals: partial fourier eventually zero
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the partial fourier eventually zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L131-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L131-L162

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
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
open GroundTheory.LocalField GroundTheory.Automorphic
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.partial_fourier_eventually_zero {ψ : AddChar F Circle} (hψ1 : ψ ≠ 1) {φ : (Fin 2 → F) → ℂ} {N : ℤ}
    (hN : ∀ (u y : F), ∀ l ∈ valBall F N, φ ![u, y + l] = φ ![u, y]) :
    ∃ M : ℤ, ∀ (u t : F), t ∉ valBall F M → pf ψ φ u t = 0 := by sorry
