-- Prove2me | Theorems.hex_07.hex_fb.Thm_GlobalTheory_CompanionTheory_RankinSelbergTorusIntegrals_ind_ball_mem
-- name    : GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.ind_ball_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:18:01.758931+00:00
-- url     : https://prove2.me/theorems/07fb3ecc-2473-52bd-ae80-47922aaecc3d
-- title:
--   Rankin Selberg Torus Integrals: ind ball mem
-- statement:
--   The Rankin Selberg Torus Integrals construction uses the ind ball mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L206-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergThirdOfSecondFourth.lean#L206-L215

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

theorem GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.ind_ball_mem (n : ℤ) : (valBall F n : Set F).indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhat F := by sorry
