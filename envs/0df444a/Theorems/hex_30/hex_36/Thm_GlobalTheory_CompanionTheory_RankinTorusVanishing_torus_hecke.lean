-- Prove2me | Theorems.hex_30.hex_36.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_torus_hecke
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_hecke
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:29.322949+00:00
-- url     : https://prove2.me/theorems/3036aca6-e621-5a93-aa29-106e0c07faa4
-- title:
--   Rankin Torus Vanishing: torus hecke
-- statement:
--   The Rankin Torus Vanishing construction uses the torus hecke property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L106-L122

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a4.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformTorusVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTorusVanishing
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {ψ : AddChar F Circle} {ω : Fˣ →* ℂˣ} {lam : ℂ} {W : GL (Fin 2) F → ℂ}

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_hecke (hψ : IsStd ψ) (hL : Law ψ ω W) (hT : TypeT lam W) {ϖ : Fˣ} {B : Finset F}
    (hR : Reps ϖ B) {a : Fˣ} (ha : 0 ≤ ord (a : F)) :
    (B.card : ℂ) * W (dg2 (a * ϖ) 1) + ((ω ϖ : ℂˣ) : ℂ) * W (dg2 (a * ϖ⁻¹) 1) =
      lam * W (dg2 a 1) := by sorry
