-- Prove2me | Theorems.hex_18.hex_d2.Thm_GlobalTheory_CompanionTheory_UnitFL_exists_matching_reps
-- name    : GlobalTheory.CompanionTheory.UnitFL.exists_matching_reps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:13:46.524809+00:00
-- url     : https://prove2.me/theorems/18d2df1d-01e2-54c1-a81c-2499d79fd7bc
-- title:
--   Unit FL: exists matching reps
-- statement:
--   The Unit FL construction uses the exists matching reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L92-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L92-L167

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section

theorem GlobalTheory.CompanionTheory.UnitFL.exists_matching_reps {G₁ G₂ : Type*} [Group G₁] [Group G₂] (ι : G₁ →* G₂)
    (θ : Monoid.End G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (γ : G₁) (c w δ : G₂)
    (hι : ∀ g, ι g ∈ K₂ ↔ g ∈ K₁) (hθι : ∀ g, θ (ι g) = ι g)
    (hc : twConj θ w δ = c)
    (hL4 : ∀ g, twConj θ g c ∈ K₂ ↔ (g⁻¹ * θ g ∈ K₂ ∧ g⁻¹ * ι γ * g ∈ K₂))
    (hcent : twCent θ c = (Subgroup.centralizer {γ}).map ι)
    (hH3 : ∀ x, x ∈ twCent θ c ↔ w * x * w⁻¹ ∈ twCent θ δ)
    (hL3 : ∀ g, g⁻¹ * θ g ∈ K₂ → ∃ y, (ι y)⁻¹ * g ∈ K₂)
    (R₁ : Set G₁)
    (hR₁c : ∀ g, ∃ r ∈ R₁, ∃ t ∈ Subgroup.centralizer {γ}, ∃ κ ∈ K₁, g = t * r * κ)
    (hR₁i : ∀ r ∈ R₁, ∀ r' ∈ R₁,
      (∃ t ∈ Subgroup.centralizer {γ}, ∃ κ ∈ K₁, r' = t * r * κ) → r = r') :
    ∃ R₂ : Set G₂,
      (∀ g, ∃ r ∈ R₂, ∃ a ∈ twCent θ δ, ∃ κ ∈ K₂, g = a * r * κ) ∧
      (∀ r ∈ R₂, ∀ r' ∈ R₂, (∃ a ∈ twCent θ δ, ∃ κ ∈ K₂, r' = a * r * κ) → r = r') ∧
      (∀ r ∈ R₁, r⁻¹ * γ * r ∈ K₁ → w * ι r ∈ R₂ ∧ twConj θ (w * ι r) δ ∈ K₂) ∧
      (∀ a ∈ R₂, twConj θ a δ ∈ K₂ → ∃ r ∈ R₁, r⁻¹ * γ * r ∈ K₁ ∧ a = w * ι r) := by sorry
