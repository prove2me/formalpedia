-- Prove2me | Theorems.hex_06.hex_a8.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_setIntegral_mul_eq_zero
-- name    : GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setIntegral_mul_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:47:52.547343+00:00
-- url     : https://prove2.me/theorems/06a8957a-77d6-4711-99a2-9085bf22f711
-- title:
--   Hyp: set Integral mul eq zero
-- statement:
--   The Hyp construction uses the set Integral mul eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L344-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJGlobalUnfoldCount.lean#L344-L369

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

theorem GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setIntegral_mul_eq_zero (h : Hyp ν u L D Λ E S) {ψ F : G → ℂ} (hψ : Measurable ψ)
    (hF : Measurable F) (hΛ : ∀ p ∈ Λ, ∀ g, ψ (p * g) * F (p * g) = ψ g * F g)
    (hFu : ∀ X g, F (u X * g) = F g) (hint : ∫⁻ g in E, ‖ψ g * F g‖ₑ ∂μ < ∞)
    (hct : ∀ g, ∫ X in D, ψ (u X * g) ∂ν = 0) (hD0 : ν D ≠ 0) (hDtop : ν D ≠ ∞) :
    ∫ g in E, ψ g * F g ∂μ = 0 := by sorry
