-- Prove2me | solution 1 for GlobalTheory.T.is_star_of_clauses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:35:33.907495+00:00
-- url     : https://prove2.me/submissions/7ba37e52-c7f8-49b8-a8f1-9f3fa9365017

import Mathlib
import Definitions.hex_5e.hex_3e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfClauses
import Definitions.hex_05.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionCellMemStarConeOrCentreless
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_b1.hex_5b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_IsStarOfClausesStatement
import Theorems.hex_88.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarOfClauses_isStarOf_of_clauses
import Theorems.hex_95.hex_23.Thm_GlobalTheory_PolFan_StarCells_isStarOf_of_clauses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell GlobalTheory.CompanionTheory.Ar.Fan
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ w ψ' : InvFun O), IsPolyFan bar q ψ → IsCentreSet bar q ψ w → (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → (∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone γ β → w.evalZ β = 0) → IsCell bar ψ' γ) → (∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X), IsCell bar ψ γ → ∀ β₀ ∈ balForms bar X, (∀ y, 0 ≤ β₀ y y) → w.evalZ β₀ = 1 → InRCone γ β₀ → ∀ (m' : ℕ) (s : Fin m' ↪ Fin m) (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsFaceCut γ s h → 0 < h β₀ → IsCell bar ψ' (Fin.cons β₀ fun j => γ (s j))) → IsStarOf bar q ψ w ψ' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.StarOfClauses.isStarOf_of_clauses | exact GlobalTheory.CompanionTheory.Ar.Fan.StarOfClauses.isStarOf_of_clauses | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.StarOfClauses.isStarOf_of_clauses <;> assumption)
end _root_.GlobalTheory.T
