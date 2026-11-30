-- Prove2me | solution 1 for GlobalTheory.ModelDescent.exists_iso_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T15:58:23.173173+00:00
-- url     : https://prove2.me/submissions/f3ca423f-cb73-4d23-97db-aa8b1ae132c2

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
import Theorems.hex_ef.hex_c2.Thm_GlobalTheory_ModelDescent_exists_hom_descent
import Theorems.hex_0f.hex_fa.Thm_GlobalTheory_ModelDescent_exists_iso_of_cover
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
theorem _root_.solution {R₀ K C : Type} [CommRing R₀] [CommRing K] [Field C] (a : R₀ →+* C) (b : K →+* C)
    (G₀ : Over (Sp R₀)) [GrpObj G₀] [Smooth G₀.hom] [IsSeparated G₀.hom] [QuasiCompact G₀.hom]
    (A : Over (Sp K)) [GrpObj A] [Smooth A.hom] [IsSeparated A.hom] (X : Over (Sp C)) [GrpObj X]
    (π : X.left ⟶ G₀.left) (φ : X.left ⟶ A.left) (hπ : IsGrpPullback X G₀ (spMap a) π)
    (hφ : IsGrpPullback X A (spMap b) φ) :
    ∃ S : Finset C, ∀ (L : Type) [Field L] (i : L →+* C) (a' : R₀ →+* L) (b' : K →+* L),
      i.comp a' = a → i.comp b' = b → (∀ x ∈ S, x ∈ i.range) →
      ∀ (H : Over (Sp L)) [GrpObj H] (π₁ : H.left ⟶ G₀.left), IsGrpPullback H G₀ (spMap a') π₁ →
        ∃ e : H ≅ (Over.pullback (spMap b')).obj A, IsMonHom e.hom := by
  obtain ⟨S, hS⟩ := exists_hom_descent a b X.hom G₀.hom A.hom π φ hπ.1 hφ.1.w
  refine ⟨S, fun L _ i a' b' ha hb hs H _ π₁ h₁ => ?_⟩
  have ea := spMap_comp_eq ha
  let j : X.left ⟶ H.left := h₁.1.lift π (X.hom ≫ spMap i) (by rw [Category.assoc, ea, hπ.1.w])
  have hj₁ : j ≫ π₁ = π := h₁.1.lift_fst _ _ _
  have hj₂ : j ≫ H.hom = X.hom ≫ spMap i := h₁.1.lift_snd _ _ _
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hS L i a' b' i.injective ha hb hs H.left H.hom π₁ j h₁.1.w hj₁ hj₂
  have f₁ : Flat (spMap i) := by
    letI := i.toAlgebra
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact (inferInstance : Module.Flat L C)
  have f₂ : Surjective (spMap i) := ⟨fun _ => ⟨default, Subsingleton.elim _ _⟩⟩
  have f₃ : IsSchemeTheoreticallyDominant (spMap i) := .of_isDominant _
  have f₄ : Smooth H.hom := MorphismProperty.of_isPullback (P := @Smooth) h₁.1 ‹_›
  exact exists_iso_of_cover (spMap b') (spMap i) A H X j ψ (h₁.cancel (hπ.congr ea.symm hj₁.symm) hj₂)
    (hφ.congr (spMap_comp_eq hb).symm hψ₁.symm) hψ₂
end GlobalTheory.ModelDescent
