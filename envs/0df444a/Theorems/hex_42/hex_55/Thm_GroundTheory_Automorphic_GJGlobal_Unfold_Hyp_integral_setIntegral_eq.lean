-- Prove2me | Theorems.hex_42.hex_55.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_integral_setIntegral_eq
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.integral_setIntegral_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:43:13.221845+00:00
-- url     : https://prove2.me/theorems/42553631-ffae-4505-a165-f9eee29c5547
-- title:
--   Hyp: integral set Integral eq
-- statement:
--   The Hyp construction uses the integral set Integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L267-L342
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L267-L342

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.integral_setIntegral_eq (h : Hyp ν u L D Λ E S) {Ψ : G → ℂ} (hΨ : Measurable Ψ)
    (hΛ : ∀ p ∈ Λ, ∀ g, Ψ (p * g) = Ψ g) (hint : ∫⁻ g in E, ‖Ψ g‖ₑ ∂μ < ∞) (hDtop : ν D ≠ ∞) :
    ∫ X in D, ∫ g in E, Ψ (u X * g) ∂μ ∂ν = (ν D).toReal * ∫ g in E, Ψ g ∂μ := by sorry
