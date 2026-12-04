-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.map_irrelevant_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:53:43.936913+00:00
-- url     : https://prove2.me/submissions/3d3f3e41-76e2-428e-8e90-508cde09fb60

import Mathlib
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial HomogeneousIdeal
variable {σ B R R' : Type} [CommRing B] [CommRing R] [CommRing R'] {y : Sp R ⟶ PJ σ B} {β : B →+* R} {v w : σ → R}
namespace GlobalTheory.ThetaObjCompare
theorem _root_.solution (β : B →+* R) (v : σ → R) :
    (irrelevant (homogeneousSubmodule σ B)).toIdeal.map (eval₂Hom β v) = ⊤ ↔ Ideal.span (Set.range v) = ⊤ := by
  suffices h : (irrelevant (homogeneousSubmodule σ B)).toIdeal.map (eval₂Hom β v) = Ideal.span (Set.range v) by rw [h]
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) (Ideal.span_le.2 ?_)
  · have h0 : homogeneousComponent 0 F = 0 := by
      have := (mem_irrelevant_iff _ F).1 hF
      rwa [GradedRing.proj_apply, ← decomposition.decompose'_apply] at *
    have h1 : F ∈ Ideal.span (Set.range (X : σ → MvPolynomial σ B)) := by
      rw [← Set.image_univ, mem_ideal_span_X_image]
      intro m hm
      by_contra hc
      have : m = 0 := by ext i; by_contra hi; exact hc ⟨i, trivial, hi⟩
      subst this
      rw [homogeneousComponent_zero, map_eq_zero_iff _ (C_injective _ _)] at h0
      exact mem_support_iff.1 hm h0
    refine (Ideal.span_le.2 ?_ : _ ≤ Ideal.comap (eval₂Hom β v) (Ideal.span (Set.range v))) h1
    rintro _ ⟨i, rfl⟩
    exact Ideal.mem_comap.2 (by rw [eval₂Hom_X']; exact Ideal.subset_span ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    rw [← eval₂Hom_X' β v i]
    exact Ideal.mem_map_of_mem _ (mem_irrelevant_of_mem _ one_pos (isHomogeneous_X B i))
end GlobalTheory.ThetaObjCompare
