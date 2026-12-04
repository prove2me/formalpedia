-- Prove2me | solution 1 for PositivityTheory.Xgn.two_torsion_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:13:35.691611+00:00
-- url     : https://prove2.me/submissions/b77dd329-3dfb-4fec-86e7-b0c3b49ccf34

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
import Definitions.hex_2b.hex_08.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsAbPartBaseChange
import Definitions.hex_d6.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionMulCardToricTorsion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_09.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TwoTorsionRankBound
import Theorems.hex_72.hex_ae.Thm_PositivityTheory_Xgn_ToricTorsionRankBounds_bound_algClosed
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G], IsSemiAbelian G → ∀ g : ℕ, SmoothOfRelativeDimension g G.hom → ∀ (k : Type) [Field k], ((2 : ℕ) : k) ≠ 0 → ∀ (x : Sp k ⟶ S) (Gk : Over (Sp k)) [GrpObj Gk] (ψ : Gk.left ⟶ G.left), IsGrpPullback Gk G x ψ → ∀ (τ : TorusExtension Gk) (m : ℕ) (Q : Fin m → (Over.mk x ⟶ G)), Function.Injective Q → (∀ i, Q i ^ 2 = 1) → (letI := τ.addCommGroup; m * 2 ^ Module.finrank ℤ τ.X ≤ 2 ^ (2 * g)) := by
  intro S G _ hG g hg k _ h2 x Gk _ ψ hψ τ m Q hQ hQ2
  let Ω := AlgebraicClosure k
  let f : Sp Ω ⟶ Sp k := spMap (algebraMap k Ω)
  haveI : Flat f := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    exact RingHom.Flat.of_isField (Field.toIsField k) _
  haveI : Surjective f := ⟨fun y => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  haveI : Epi f := Flat.epi_of_flat_of_surjective f
  have hp := isGrpPullback_pullback G (f ≫ x)
  obtain ⟨e, he, -⟩ := grpPullback_iso ((isGrpPullback_pullback Gk f).comp hψ) hp
  haveI := he
  let E : TorusExtension ((Over.pullback (f ≫ x)).obj G) :=
    torusExtOfIso e (GlobalTheory.CompanionTheory.Ar.Cusp.PtHt.Arch.AbPartBC.torusExtBC f τ)
  have hg' : SmoothOfRelativeDimension g ((Over.pullback (f ≫ x)).obj G).hom :=
    (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback (IsPullback.of_hasPullback _ _) hg
  have h2' : ((2 : ℕ) : Ω) ≠ 0 := by
    rw [← map_natCast (algebraMap k Ω)]
    exact (map_ne_zero _).2 h2
  have hinj : Function.Injective (pushHom hp (𝟙_ (Over (Sp Ω)))) := by
    intro a b hab
    have e : a.left ≫ pullback.fst G.hom (f ≫ x) = b.left ≫ pullback.fst G.hom (f ≫ x) :=
      congrArg (fun z => z.left) hab
    exact Over.OverMorphism.ext (hp.1.hom_ext e ((Over.w a).trans (Over.w b).symm))
  let U : Over.mk ((𝟙_ (Over (Sp Ω))).hom ≫ f ≫ x) ⟶ Over.mk x :=
    Over.homMk f (Category.id_comp (f ≫ x)).symm
  let P : Fin m → (𝟙_ (Over (Sp Ω)) ⟶ (Over.pullback (f ≫ x)).obj G) := fun i =>
    Over.homMk (hp.1.lift (U ≫ Q i).left (𝟙_ (Over (Sp Ω))).hom (Over.w (U ≫ Q i))) (hp.1.lift_snd _ _ _)
  have hP : ∀ i, pushHom hp (𝟙_ (Over (Sp Ω))) (P i) = preHom U (Q i) := fun i =>
    Over.OverMorphism.ext (hp.1.lift_fst _ _ _)
  refine PositivityTheory.Xgn.ToricTorsionRankBounds.bound_algClosed Ω _ E g 2 (ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsSemiAbelian.pullback (f ≫ x) G hG) hg' h2' m P ?_ ?_
  · intro a b hab
    have h1 : preHom U (Q a) = preHom U (Q b) := by rw [← hP, ← hP, hab]
    have h3 : f ≫ (Q a).left = f ≫ (Q b).left := congrArg (fun z => z.left) h1
    exact hQ (Over.OverMorphism.ext ((cancel_epi f).1 h3))
  · intro i
    apply hinj
    rw [map_pow, hP, ← map_pow, hQ2, map_one, map_one]
end PositivityTheory.Xgn
