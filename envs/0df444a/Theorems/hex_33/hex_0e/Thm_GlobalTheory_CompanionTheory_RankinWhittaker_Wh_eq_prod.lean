-- Prove2me | Theorems.hex_33.hex_0e.Thm_GlobalTheory_CompanionTheory_RankinWhittaker_Wh_eq_prod
-- name    : GlobalTheory.CompanionTheory.RankinWhittaker.Wh_eq_prod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:01.056999+00:00
-- url     : https://prove2.me/theorems/330e40af-e91b-598b-92c7-c8ae6b312eed
-- title:
--   Rankin Whittaker: Wh eq prod
-- statement:
--   The Rankin Whittaker construction uses the Wh eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L50-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EisensteinEulerProduct.lean#L50-L93

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_e7.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinEulerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3 Ad3.R
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinWhittaker

theorem GlobalTheory.CompanionTheory.RankinWhittaker.Wh_eq_prod {N : ℕ} {ω : HeckeCharacter ℚ} {φ : G2 → ℂ}
    {μ₁ μ₂ : ∀ v : Pl, (Qv v)ˣ →* ℂˣ} {φ₀ : ∀ v : Pl, (Fin 2 → Qv v) → ℂ}
    (hglob : ∀ κ : KA, (∀ w, infAt w κ.1 = 1) → (∀ v, pOf v ∣ N → finAt v κ.1 = 1) → ∀ g, φ (g * κ.1) = φ g)
    (hmod : Mod N ω (Wh φ) μ₁ μ₂ φ₀) (hloc : ∀ (v : Pl) (x : GL (Fin 2) (Qv v)), ∃ h, IsLoc2 v x h)
    (T : Finset Pl) : ∀ g : G2, (∀ v ∉ T, finAt v g ∈ integralGL (Qv v) 2 ∧ (pOf v ∣ N → finAt v g = 1)) →
      Wh φ g = Wh φ (realEmb (realPart g)) *
        ∏ v ∈ T, W2 (localAdelicChar ℚ v) (μ₁ v) (μ₂ v) (φ₀ v) (finAt v g) := by sorry
