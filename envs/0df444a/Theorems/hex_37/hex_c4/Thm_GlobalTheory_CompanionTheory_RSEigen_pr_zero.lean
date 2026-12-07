-- Prove2me | Theorems.hex_37.hex_c4.Thm_GlobalTheory_CompanionTheory_RSEigen_pr_zero
-- name    : GlobalTheory.CompanionTheory.RSEigen.pr_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:12:44.107878+00:00
-- url     : https://prove2.me/theorems/37c451e7-b26b-5ca2-8baa-c48069b00bff
-- title:
--   RSEigen: pr zero
-- statement:
--   The RSEigen construction uses the pr zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftFourierCoefficients.lean#L98-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftFourierCoefficients.lean#L98-L108

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_f0.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftFourierCoefficients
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
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSEigen
open Ad3 Ad3.R
variable {μ : Measure G2} {𝓕 : Set G2} {mK : Measure KA} {𝓓 : Set Jd} {φ : G2 → ℂ}

theorem GlobalTheory.CompanionTheory.RSEigen.pr_zero (hS : Set0 μ 𝓕 mK 𝓓) (hG : G1) {ω : HeckeCharacter ℚ} (hc : Continuous φ)
    (hb : ∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C) (hl : LInv φ)
    (hz : ∀ (z : Jd) g, φ (dg2 z z * g) = (ω.toIdele z : ℂ) * φ g) {Y X X' : G2} {w w' : ℂ} (hw : ‖w‖ = 1)
    (hX : ∀ g, φ (g * X) = w * φ g) (hX' : ∀ g, φ (g * X') = w' * φ g) (hcomm : X * Y = Y * X')
    (hne : w ≠ w') : pr μ 𝓕 φ Y 1 = 0 := by sorry
