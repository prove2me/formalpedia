-- Prove2me | Theorems.hex_03.hex_62.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_exists_box_pf
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.exists_box_pf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:42.405514+00:00
-- url     : https://prove2.me/theorems/03622f4d-4e05-51d3-8577-c7f9df5ed0ab
-- title:
--   Rankin Selberg Torus Integrals: exists box pf
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the exists box pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L185-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L185-L204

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.exists_box_pf {ψ : AddChar F Circle} (hψ : Continuous ψ) (hψ1 : ψ ≠ 1) {φ : (Fin 2 → F) → ℂ} (hφ : SB φ) :
    ∃ (M : ℤ) (C : ℝ), (∀ u t, ‖pf ψ φ u t‖ ≤ C) ∧ ∀ u t, pf ψ φ u t ≠ 0 → u ∈ valBall F M ∧ t ∈ valBall F M := by sorry
