-- Prove2me | Theorems.hex_25.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_combine_6426a6b4eddd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_combine_6426a6b4eddd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T12:03:32.794118+00:00
-- url     : https://prove2.me/theorems/25cbbb82-496b-50ff-b7ce-72cc17ca31b8
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model combine 6426a6b4eddd: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model combine 6426a6b4eddd
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model combine 6426a6b4eddd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Model combine 6426a6b4eddd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L35-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftModel.lean#L35-L97

import Mathlib
import Definitions.hex_96.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftSpread
import Definitions.hex_1c.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftAtPrime
import Definitions.hex_ac.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelNef
import Definitions.hex_60.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftModelGen
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_dd.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_combine_6426a6b4eddd {K : Type} [Fintype K] {ι : K → Type} {Ω : Type} [Field Ω]
    (y : (Σ k, ι k) → Ω) (n : K → ℤ) {m : ℕ} (hm0 : m ≠ 0) {r₁ : ℕ} (x₁ : Fin r₁ → Ω)
    (hx₁ : ∀ j, x₁ j ∈ chartLat y n 1)
    (hg₁ : ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ (e : ℕ) (u : Fin r₁ → Ω), (∀ j, u j ∈ chartRingZ y c) ∧
      ∑ j, u j * (x₁ j * ∏ k, y ⟨k, c k⟩ ^ (-n k)) = (m : Ω) ^ e)
    (rP : ℕ → ℕ) (xP : ∀ p, Fin (rP p) → Ω) (hxP : ∀ p ∈ m.primeFactors, ∀ j, xP p j ∈ chartLat y n 1)
    (hgP : ∀ p ∈ m.primeFactors, ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → ∃ (u : Fin (rP p) → Ω) (v : Ω),
      (∀ j, u j ∈ chartRingZ y c) ∧ v ∈ chartRingZ y c ∧
        ∑ j, u j * (xP p j * ∏ k, y ⟨k, c k⟩ ^ (-n k)) + p * v = 1)
    {r₃ : ℕ} (x₃ : Fin r₃ → Ω) (hx₃ : ∀ j, x₃ j ∈ chartLat y n 1) :
    ∃ F : Finset Ω, (∀ f ∈ F, f ∈ chartLat y n 1) ∧ KH.GeneratesOn y n (fun f : F => (f : Ω)) ∧
      ∀ j, x₃ j ∈ F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftModel».«combine» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftModel_combine_6426a6b4eddd
