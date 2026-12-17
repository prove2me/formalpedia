-- Prove2me | Theorems.hex_14.hex_fa.Thm_GlobalTheory_PolFan_StarKey_exists_starFun_strict
-- name    : GlobalTheory.PolFan.StarKey.exists_starFun_strict
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:52:46.057479+00:00
-- url     : https://prove2.me/theorems/14fa2201-97cd-5fd3-8d86-ceaaacad4da2
-- title:
--   Star Key: exists star Fun strict
-- statement:
--   The Star Key construction uses the exists star Fun strict property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionFunctionIntegralStrictlyCon.lean#L14-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsStarSubdivisionFunctionIntegralStrictlyCon.lean#L14-L133

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_93.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLeStatement
import Definitions.hex_3e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBoundsStatement
import Definitions.hex_b0.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeStrictnessGapOffCentresStatement
import Definitions.hex_9b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeOnCentreCellStatement
import Definitions.hex_32.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedGeneratorsStarSubdivisionConeStatement
import Definitions.hex_d5.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionEstimateOffCentreCellStatement
import Definitions.hex_fc.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStarSubdivisionFunctionIntegralStrictlyCon
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarKey

theorem GlobalTheory.PolFan.StarKey.exists_starFun_strict : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (q : ℕ) (ψ w : InvFun (𝓞 E)), (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Dominates H.bar X) → IsPolyFan H.bar q ψ → IsCentreSet H.bar q ψ w → ∃ K D : ℕ, 0 < K ∧ 0 < D ∧ (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → ∃ n : ℤ, (starFun H.bar ψ w K D).evalZ β = n) ∧ (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell H.bar ψ γ → (∀ β ∈ balForms H.bar X, (∀ y, 0 ≤ β y y) → InRCone γ β → w.evalZ β = 0) → IsStrict H.bar (starFun H.bar ψ w K D) γ) ∧ (∀ (X : Type) [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X], Module.finrank (𝓞 E) X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell H.bar ψ γ → ∀ β₀ ∈ balForms H.bar X, (∀ y, 0 ≤ β₀ y y) → w.evalZ β₀ = 1 → InRCone γ β₀ → ∀ (m' : ℕ) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsFaceCut γ s h → 0 < h β₀ → IsStrict H.bar (starFun H.bar ψ w K D) (Fin.cons β₀ fun j => γ (s j))) := by sorry
