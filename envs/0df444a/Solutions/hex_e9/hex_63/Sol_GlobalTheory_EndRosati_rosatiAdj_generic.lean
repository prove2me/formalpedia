-- Prove2me | solution 1 for GlobalTheory.EndRosati.rosatiAdj_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:23.83853+00:00
-- url     : https://prove2.me/submissions/87ed2e7c-ae9e-4b63-ab05-ccc75813c104

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Definitions.hex_91.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceThickening
import Definitions.hex_6a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGenRosati
import Definitions.hex_65.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Jets_SurjectiveAppTopSqCube
import Definitions.hex_34.hex_52.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RosatiAdjointAbelianPartAndClassifyingMapLinear
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_f3.hex_df.Thm_GlobalTheory_ChartBaseChange_push_mul
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_ed.hex_5c.Thm_GlobalTheory_EndRosati_gen_iff_sum
import Theorems.hex_59.hex_ec.Thm_GlobalTheory_EndRosati_push_comp
import Theorems.hex_9c.hex_75.Thm_GlobalTheory_EndRosati_push_mul
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_93.hex_3a.Thm_P2M_GlobalTheory_EndRosati_ros_push__ed250746c023
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G] (U : UnifPre I D A G)
namespace GlobalTheory.EndRosati
theorem _root_.solution {f g : G ⟶ G} {a b : A.A ⟶ A.A}
    (hf : (Over.pullback (jK R)).map f ≫ U.gen.hom = U.gen.hom ≫ a)
    (hg : (Over.pullback (jK R)).map g ≫ U.gen.hom = U.gen.hom ≫ b)
    (u : LB.Gen (LB.LinComb U.LG.L (rosatiφ G f g) rosatiε)) (hu : u.IsGen) : RosatiAdj A.A A.L a b := by
  have := U.gen_hom
  let κ : (Over.map (jK R)).obj ((Over.pullback (jK R)).obj G) ⟶ G :=
    Over.homMk (pullback.fst G.hom (jK R)) pullback.condition
  let p : (Over.map (jK R)).obj A.A ⟶ G := push κ U.gen.inv
  have hp : ∀ {f : G ⟶ G} {a : A.A ⟶ A.A}, (Over.pullback (jK R)).map f ≫ U.gen.hom = U.gen.hom ≫ a →
      push p a = p ≫ f := fun {f a} h => by
    have e : a ≫ U.gen.inv = U.gen.inv ≫ (Over.pullback (jK R)).map f := by
      rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]
    have e' : push κ ((Over.pullback (jK R)).map f) = κ ≫ f := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
    exact (Functor.map_comp_assoc _ _ _ _).symm.trans ((congrArg (push κ) e).trans (push_comp κ e' _))
  have hc : pull p.left (cls _ U.LG.isLB) = cls _ A.isLB := by
    have e := (cls_eq_iff (LB.isLB_pull A.isLB _) (LB.isLB_pull U.LG.isLB _)).2 U.ext
    refine (pull_comp U.gen.inv.left (pullback.fst G.hom (jK R)) _).trans ((congrArg _ e.symm).trans ?_)
    rw [cls_pull A.isLB, ← pull_comp, ← Over.comp_left, Iso.inv_hom_id]
    exact pull_id _
  have := (gen_iff_sum U.LG.isLB _ _).1 ⟨_, DVR.pullGen_isGen _ _ _ _ hu
    (lift (push p (fst A.A A.A)) (push p (snd A.A A.A))).left⟩
  obtain ⟨t, ht⟩ := (gen_iff_sum A.isLB (rosatiφ A.A a b) rosatiε).2
    (Eq.trans (Finset.sum_congr rfl fun k _ => congrArg (rosatiε k • ·) (by
      refine Eq.trans ?_ (congrArg (pull · _) (ros_push' p (push_mul p U.gen.inv rfl) (hp hf) (hp hg) k).symm)
      exact (congrArg _ hc.symm).trans (pull_comp _ _ _).symm)) this)
  exact fun _ => ⟨⊤, trivial, LB.pullGen _ _ _ t _, DVR.pullGen_isGen _ _ _ _ ht _⟩
end GlobalTheory.EndRosati
