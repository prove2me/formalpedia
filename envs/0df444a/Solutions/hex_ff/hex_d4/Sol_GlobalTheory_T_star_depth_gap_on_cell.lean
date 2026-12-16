-- Prove2me | solution 1 for GlobalTheory.T.star_depth_gap_on_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:54:56.554479+00:00
-- url     : https://prove2.me/submissions/9d8a654c-08af-4464-a272-3a91d52d4e23

import Mathlib
import Definitions.hex_18.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthGapOnCell
import Definitions.hex_34.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthLeStrictnessGapOffCentres
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_de.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_StarDepthGapOnCellStatement
import Theorems.hex_6e.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_Fan_StarDepthGap_starDepth_le_gap
import Theorems.hex_c3.hex_cb.Thm_GlobalTheory_PolFan_StarGap_starDepth_le_gap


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
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] (bar : O → O), CMOrd O bar → ∀ (q : ℕ) (ψ w : InvFun O), IsPolyFan bar q ψ → IsCentreSet bar q ψ w → ∀ (X : Type) [AddCommGroup X] [Module O X] [Module.Finite O X] [Module.Projective O X], Module.finrank O X ≤ q → ∀ (m : ℕ) (γ : Fin m → LinearMap.BilinForm ℤ X) (N : ℕ) (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ), IsCell bar ψ γ → (∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → InRCone γ β → w.evalZ β = 0) → 0 < N → StrictWith bar ψ N ℓ γ → ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → (starDepth bar ψ w).evalZ β ≤ ℓ β - N * ψ.evalZ β := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fan.StarDepthGap.starDepth_le_gap | exact GlobalTheory.CompanionTheory.Ar.Fan.StarDepthGap.starDepth_le_gap | (intros; apply GlobalTheory.CompanionTheory.Ar.Fan.StarDepthGap.starDepth_le_gap <;> assumption)
end _root_.GlobalTheory.T
