-- Prove2me | Theorems.hex_3f.hex_f6.Thm_GlobalTheory_CompanionTheory_RankinTorusVanishing_torus_pow_eq_zero
-- name    : GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_pow_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:13.068589+00:00
-- url     : https://prove2.me/theorems/3ff64c46-9013-549e-87bf-ea5489d3a307
-- title:
--   Rankin Torus Vanishing: torus pow eq zero
-- statement:
--   The Rankin Torus Vanishing construction uses the torus pow eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L128-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformTorusVanishing.lean#L128-L144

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

theorem GlobalTheory.CompanionTheory.RankinTorusVanishing.torus_pow_eq_zero (hψ : IsStd ψ) (hL : Law ψ ω W) (hT : TypeT lam W) {ϖ : Fˣ}
    {B : Finset F} (hR : Reps ϖ B) (h1 : W 1 = 0) (n : ℕ) :
    W (dg2 (ϖ ^ (n : ℤ)) 1) = 0 ∧ W (dg2 (ϖ ^ ((n : ℤ) - 1)) 1) = 0 := by sorry
