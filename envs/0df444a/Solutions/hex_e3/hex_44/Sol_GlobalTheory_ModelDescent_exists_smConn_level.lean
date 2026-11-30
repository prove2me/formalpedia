-- Prove2me | solution 1 for GlobalTheory.ModelDescent.exists_smConn_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:50:55.709393+00:00
-- url     : https://prove2.me/submissions/ea5faed4-62f2-4f3a-adc2-d0e43d33c55b

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_fe.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsSchemeTheoreticallyDominantSpecOfInjective
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GroupSchemeMorphismDescends
import Definitions.hex_e4.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothGrpSchemeDescendsToFgSubring
import Definitions.hex_a5.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SmConnModelDescends
import Theorems.hex_27.hex_2b.Thm_GlobalTheory_ModelDescent_spMap_comp_eq
import Theorems.hex_ea.hex_b0.Thm_GlobalTheory_GrpFlatDesc_geometricallyConnected_of_isPullback
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_77.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_grpPullback_iso
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
open GlobalTheory GlobalTheory.ModelDescent
namespace GlobalTheory.ModelDescent
theorem _root_.solution {R₀ W R : Type} [CommRing R₀] [CommRing W] [CommRing R] (c : R₀ →+* W) (w : W →+* R)
    [Surjective (spMap w)] (G₀ : Over (Sp R₀)) [GrpObj G₀] [IsCommMonObj G₀] [Smooth G₀.hom] [IsSeparated G₀.hom]
    [QuasiCompact G₀.hom] (G' : Over (Sp R)) [GrpObj G'] [GeometricallyConnected G'.hom] (φ₀ : G'.left ⟶ G₀.left)
    (hφ₀ : IsGrpPullback G' G₀ (spMap (w.comp c)) φ₀) :
    ∃ (G : Over (Sp W)) (_ : GrpObj G) (ε : (Over.pullback (spMap w)).obj G ≅ G') (π : G.left ⟶ G₀.left),
      SmConn G ∧ IsMonHom ε.hom ∧ IsGrpPullback G G₀ (spMap c) π := by
  have ec : spMap w ≫ spMap c = spMap (w.comp c) := spMap_comp_eq rfl
  let G := (Over.pullback (spMap c)).obj G₀
  have q₀ : IsGrpPullback G G₀ (spMap c) (pullback.fst G₀.hom (spMap c)) := isGrpPullback_pullback G₀ _
  let χ : G'.left ⟶ G.left := pullback.lift φ₀ (G'.hom ≫ spMap w) (by rw [Category.assoc, ec, hφ₀.1.w])
  have hχ₁ : χ ≫ pullback.fst G₀.hom (spMap c) = φ₀ := pullback.lift_fst _ _ _
  have hχ₂ : χ ≫ G.hom = G'.hom ≫ spMap w := pullback.lift_snd _ _ _
  have q₁ : IsGrpPullback G' G (spMap w) χ := q₀.cancel (hφ₀.congr ec.symm hχ₁.symm) hχ₂
  obtain ⟨ε, hε, -⟩ := grpPullback_iso (isGrpPullback_pullback G (spMap w)) q₁
  exact ⟨G, inferInstance, ε, _, ⟨inferInstance, MorphismProperty.of_isPullback (P := @Smooth) q₀.1 ‹_›,
    MorphismProperty.of_isPullback (P := @IsSeparated) q₀.1 ‹_›,
    MorphismProperty.of_isPullback (P := @QuasiCompact) q₀.1 ‹_›,
    GrpFlatDesc.geometricallyConnected_of_isPullback q₁.1⟩, hε, q₀⟩
end GlobalTheory.ModelDescent
