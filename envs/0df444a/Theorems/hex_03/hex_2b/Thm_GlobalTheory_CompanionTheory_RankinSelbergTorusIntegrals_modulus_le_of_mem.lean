-- Prove2me | Theorems.hex_03.hex_2b.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_modulus_le_of_mem
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.modulus_le_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:16.581703+00:00
-- url     : https://prove2.me/theorems/032b6eee-c07a-5f9b-8be8-f2fd8662a6b0
-- title:
--   Rankin Selberg Torus Integrals: modulus le of mem
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the modulus le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L232-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L232-L240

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.modulus_le_of_mem {M : ℤ} {x : F} (hx : x ∈ valBall F M) :
    (modulus x : ℝ) ≤ (residueCard F : ℝ) ^ (-M) := by sorry
