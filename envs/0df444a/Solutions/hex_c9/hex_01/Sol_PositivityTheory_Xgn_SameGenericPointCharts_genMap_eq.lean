-- Prove2me | solution 1 for PositivityTheory.Xgn.SameGenericPointCharts.genMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:31:16.90527+00:00
-- url     : https://prove2.me/submissions/bc2d71a9-14b1-4b0e-9ef7-0e41905766ab

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_47.hex_fe.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SameGenericPointCharts
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.SameGenericPointCharts
namespace PositivityTheory.Xgn.SameGenericPointCharts
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    {R : Type} [CommRing R] [IsLocalRing R] (φ : R →+* Ω) (w : Spec (CommRingCat.of R) ⟶ X)
    (hw : Spec.map (CommRingCat.ofHom φ) ≫ w = ξ) (h : GlobalTheory.CompanionTheory.Ar.genPt ξ ⤳ w (IsLocalRing.closedPoint R)) :
    genMap ξ ⟨_, h⟩ = φ.comp (Scheme.stalkClosedPointTo w).hom := by
  have h' : ξ (IsLocalRing.closedPoint Ω) ⤳ w (IsLocalRing.closedPoint R) := h
  have key : X.presheaf.stalkSpecializes h' ≫ Scheme.stalkClosedPointTo ξ
      = Scheme.stalkClosedPointTo w ≫ CommRingCat.ofHom φ := by
    apply Spec.map_injective
    rw [← cancel_mono (X.fromSpecStalk (w (IsLocalRing.closedPoint R)))]
    rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk, hw, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ
  exact congrArg CommRingCat.Hom.hom key
end PositivityTheory.Xgn.SameGenericPointCharts
