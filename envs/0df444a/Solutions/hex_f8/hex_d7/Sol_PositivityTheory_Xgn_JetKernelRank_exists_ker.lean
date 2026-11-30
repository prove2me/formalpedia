-- Prove2me | solution 1 for PositivityTheory.Xgn.JetKernelRank.exists_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:08:39.952266+00:00
-- url     : https://prove2.me/submissions/a5f07e86-cb4f-41e7-ae59-7418d282b3cf

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_e1.hex_ec.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdAd
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_29.hex_cd.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBSer
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FibreRankCompOfSurjective
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_41.hex_61.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatAndSurjectiveOfIsFiniteAbelianEnd
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_e3.hex_54.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LocallyQuasiFiniteOfFiniteGeometricPoints
import Definitions.hex_5a.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FormalGermDimensionUnique
import Definitions.hex_74.hex_fe.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GermCompOneAssocOfConstantCoeffZero
import Definitions.hex_6e.hex_70.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelRankMultiplicationCharP
import Theorems.hex_3d.hex_68.Thm_GlobalTheory_CompanionTheory_Ar_Conj_IsMapOf_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_a3.hex_ef.Thm_GlobalTheory_IsBicharacter_one
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
local notation "hm" φ:max => Formalism.L2.Pj.homAt (𝟙 (Sp _)) φ
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.JetKernelRank
noncomputable section
open Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1.GermD TensorProduct
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] {f : G ⟶ G} {A : Type} [CommRing A] [Algebra k A]
namespace PositivityTheory.Xgn.JetKernelRank
theorem _root_.solution (i : Sp A ⟶ G.left) (hp : IsPullback i (spMap (algebraMap k A)) f.left (η[G]).left) :
    ∃ κ : Ov k A ⟶ G, κ ≫ f = 1 ∧ ∀ (T : Over (Sp k)) (x : T ⟶ G), x ≫ f = 1 → ∃! y : T ⟶ Ov k A, y ≫ κ = x := by
  have e : (η[G]).left ≫ G.hom = 𝟙 _ := Over.w _
  have hi : i ≫ G.hom = spMap (algebraMap k A) ≫ 𝟙 _ := by
    rw [← Over.w f, ← Category.assoc, hp.w, Category.assoc, e]; rfl
  have one : ∀ T : Over (Sp k), (1 : T ⟶ G).left = T.hom ≫ (η[G]).left := fun T => by
    rw [Hom.one_def, Over.comp_left, Over.toUnit_left]
  refine ⟨Over.homMk i hi, Over.OverMorphism.ext ?_, fun T x hx => ?_⟩
  · rw [one]
    exact hp.w.trans (congrArg (· ≫ _) (Category.comp_id _).symm)
  · have hx' : x.left ≫ f.left = T.hom ≫ (η[G]).left := (congrArg (fun q => q.left) hx).trans (one T)
    refine ⟨Over.homMk (hp.lift _ _ hx') ((Category.assoc _ _ _).symm.trans
      ((Category.comp_id _).trans (hp.lift_snd _ _ _))), Over.OverMorphism.ext (hp.lift_fst _ _ _), fun y hy => ?_⟩
    refine Over.OverMorphism.ext (hp.hom_ext ((congrArg (fun q => q.left) hy).trans (hp.lift_fst _ _ _).symm) ?_)
    have := Over.w y
    change _ ≫ _ ≫ 𝟙 _ = _ at this
    rw [Category.comp_id] at this
    exact this.trans (hp.lift_snd _ _ _).symm
end PositivityTheory.Xgn.JetKernelRank
