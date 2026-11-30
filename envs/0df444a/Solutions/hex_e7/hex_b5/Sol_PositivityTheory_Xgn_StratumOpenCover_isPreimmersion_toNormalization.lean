-- Prove2me | solution 1 for PositivityTheory.Xgn.StratumOpenCover.isPreimmersion_toNormalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:36.380174+00:00
-- url     : https://prove2.me/submissions/53094516-c791-4703-8c08-49335998df5c

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_65.hex_31.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_IsPreimmersionToNormalization
import Theorems.hex_46.hex_94.Thm_PositivityTheory_Xgn_StratumOpenCover_isPreimmersion_val
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.StratumOpenCover
namespace PositivityTheory.Xgn.StratumOpenCover
theorem _root_.solution (Z : Scheme.{0}) [IsIntegral Z] {L : Type} [Field L]
    (φ : Z.presheaf.stalk (genericPoint Z) ⟶ .of L) (hφ : φ.hom.Finite) :
    IsPreimmersion (Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z)).toNormalization := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint Z)) isOpen_univ
  set f := Spec.map φ ≫ Z.fromSpecStalk (genericPoint Z) with hf
  have htop : f ⁻¹ᵁ U = ⊤ := by
    refine top_le_iff.mp fun x _ => ?_
    change f x ∈ U
    rw [hf, Scheme.Hom.comp_apply]
    have : Z.fromSpecStalk (genericPoint Z) (Spec.map φ x) ∈
        Set.range (Z.fromSpecStalk (genericPoint Z)) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact this.mem_open U.isOpen hxU
  let := (f.app U).hom.toAlgebra
  let ψ : CommRingCat.of L ⟶ Γ(Spec (.of L), f ⁻¹ᵁ U) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).presheaf.map (homOfLE le_top).op
  have : IsIso (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)) := ⟨homOfLE htop.ge, rfl, rfl⟩
  have hψ : IsIso ψ := inferInstance
  have happ : f.app U = Z.presheaf.germ U _ hxU ≫ φ ≫ ψ := by
    simp only [f, ψ, Scheme.Hom.comp_app, Scheme.fromSpecStalk_app hxU, Category.assoc]
    rw [Scheme.Hom.naturality, Scheme.ΓSpecIso_inv_naturality_assoc φ]
    rfl
  have : Nonempty U := ⟨⟨_, hxU⟩⟩
  let : Algebra Z.functionField L := φ.hom.toAlgebra
  let : Algebra Γ(Z, U) L := (Z.presheaf.germ U _ hxU ≫ φ).hom.toAlgebra
  have : IsScalarTower Γ(Z, U) Z.functionField L := .of_algebraMap_eq fun _ => rfl
  have : IsFractionRing Γ(Z, U) Z.functionField := functionField_isFractionRing_of_isAffineOpen Z U hU
  have : Module.Finite Z.functionField L := hφ
  have : Algebra.IsAlgebraic Γ(Z, U) L :=
    (IsFractionRing.comap_isAlgebraic_iff (K := Z.functionField)).mpr inferInstance
  have hinj : Function.Injective (algebraMap Γ(Z, U) L) := by
    rw [IsScalarTower.algebraMap_eq Γ(Z, U) Z.functionField L]
    exact (algebraMap Z.functionField L).injective.comp (IsFractionRing.injective _ _)
  let e : L ≃ₐ[Γ(Z, U)] Γ(Spec (.of L), f ⁻¹ᵁ U) :=
    { (asIso ψ).commRingCatIsoToRingEquiv with
      commutes' := fun a => by
        change ((Z.presheaf.germ U _ hxU ≫ φ) ≫ ψ).hom a = (f.app U).hom a
        rw [happ, Category.assoc] }
  have h1 := isPreimmersion_val Γ(Z, U) Γ(Spec (.of L), f ⁻¹ᵁ U) L hinj e
  have h2 := f.ι_toNormalization ⟨U, hU⟩
  have hW : IsAffineOpen (f ⁻¹ᵁ U) := htop ▸ isAffineOpen_top _
  have h3 : IsIso (f ⁻¹ᵁ U).toSpecΓ := by
    rw [← hW.isoSpec_hom]; infer_instance
  have h4 : IsIso (f ⁻¹ᵁ U).ι := by
    rw [htop]; exact inferInstanceAs (IsIso (Spec (.of L)).topIso.hom)
  have h5 : IsPreimmersion ((f ⁻¹ᵁ U).ι ≫ f.toNormalization) := by
    rw [h2]
    have h7 : IsOpenImmersion (f.normalizationOpenCover.f ⟨U, hU⟩) := f.normalizationOpenCover.map_prop _
    have h8 : IsPreimmersion (f.normalizationOpenCover.f ⟨U, hU⟩) :=
      (fun {X Y : Scheme.{0}} (g : X ⟶ Y) (_ : IsOpenImmersion g) => (inferInstance : IsPreimmersion g)) _ h7
    exact @IsPreimmersion.comp _ _ _ _ _ inferInstance (@IsPreimmersion.comp _ _ _ _ _ h1 h8)
  have h6 : IsPreimmersion (inv (f ⁻¹ᵁ U).ι ≫ (f ⁻¹ᵁ U).ι ≫ f.toNormalization) := inferInstance
  rwa [IsIso.inv_hom_id_assoc] at h6
end PositivityTheory.Xgn.StratumOpenCover
