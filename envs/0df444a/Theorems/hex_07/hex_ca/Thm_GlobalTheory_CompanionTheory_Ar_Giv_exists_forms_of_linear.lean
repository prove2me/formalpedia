-- Prove2me | Theorems.hex_07.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Giv_exists_forms_of_linear
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.exists_forms_of_linear
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:00:07.162711+00:00
-- url     : https://prove2.me/theorems/07caffd2-f280-5af4-aedf-3d96b9a19818
-- title:
--   Giv: exists forms of linear
-- statement:
--   The Giv construction uses the exists forms of linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L14-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L14-L53

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.Giv.exists_forms_of_linear {k R A : Type*} [Field k] [CommRing R] [AddCommGroup A] (σ₀ : k →+* R) {n : ℕ}
    (E : A →+ (Fin n → k)) (Λ : A →+ R)
    (hact : ∀ (c : k) (φ : A), ∃ φ' : A, E φ' = c • E φ ∧ Λ φ' = σ₀ c * Λ φ)
    (hker : ∀ φ, E φ = 0 → Λ φ = 0) :
    ∃ W : Fin n → R, ∀ φ, ∑ j, σ₀ (E φ j) * W j = Λ φ := by sorry
