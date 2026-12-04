-- Prove2me | solution 1 for GlobalTheory.ClosedPol.pol_of_second_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:51:34.664236+00:00
-- url     : https://prove2.me/submissions/953aa974-620d-40f0-842a-c0698bb1fec4

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialLocal
import Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FlatQuotientIsoOfSameKernel
import Definitions.hex_30.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ESecCompOfIsGrpPullback
import Definitions.hex_f1.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullbackKernelBaseChange
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_b9.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapDescends
import Definitions.hex_37.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveCubeBaseChange
import Definitions.hex_bd.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProperRelAmpleKTrivOfFieldExtension
import Definitions.hex_35.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolOfSecondQuotient
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ClosedPol_pol_pull
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_53.hex_dd.Thm_GlobalTheory_SplitTorus_connectedSpace_of_isLocalRing
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_f5.hex_c1.Thm_GlobalTheory_flatQuotient_iso_of_same_kernel
import Theorems.hex_40.hex_30.Thm_GlobalTheory_isCPMap_descends
import Theorems.hex_81.hex_96.Thm_GlobalTheory_splitTorus_hom_proper_trivial_local
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_58.hex_e5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_of_iso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.ClosedPol
namespace GlobalTheory.ClosedPol
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {X X' : Type}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] [AddCommGroup X'] [Module.Free ℤ X'] [Module.Finite ℤ X']
    {G : Over (Spec (CommRingCat.of A))} [GrpObj G] [IsCommMonObj G] [ConnectedSpace G.left] (Q : TQ G X) {P : CP G}
    (D : Q.Desc P) {B₁ : Over (Spec (CommRingCat.of A))} [GrpObj B₁] [IsProper B₁.hom] (q : G ⟶ B₁)
    (i : splitTorus _ X' ⟶ G) [hq : IsMonHom q] [hi : IsMonHom i] [Flat q.left] [Surjective q.left]
    [QuasiCompact q.left] (ker : IsPullback i (toUnit _) q (η[B₁])) {S : Scheme.{0}} [IsAffine S]
    {f : Spec (CommRingCat.of A) ⟶ S} {B : Over S} [GrpObj B] [IsCommMonObj B] (M : CP B) {b : B₁.left ⟶ B.left}
    (hb : IsGrpPullback B₁ B f b) {hw w} (H : IsCPMap P M f (q.left ≫ b) hw w)
    (hM : RelAmple B M.L.L ∧ KTriv B M.L.L) : RelAmple Q.B D.M.L.L ∧ KTriv Q.B D.M.L.L := by
  have := Q.q_hom
  have := Q.i_hom
  have := Q.q_affine
  have := Q.isAb.proper
  have : ConnectedSpace (Spec (CommRingCat.of A)) := SplitTorus.connectedSpace_of_isLocalRing A
  obtain ⟨β, hβ, e⟩ := GlobalTheory.flatQuotient_iso_of_same_kernel _ G B₁ Q.B _ _ q i Q.q Q.i hq hi inferInstance inferInstance
    inferInstance ker Q.q_hom Q.i_hom Q.q_flat Q.q_surj inferInstance Q.isKernel
    (GlobalTheory.splitTorus_hom_proper_trivial_local A X B₁ _ inferInstance)
    (GlobalTheory.splitTorus_hom_proper_trivial_local A X' Q.B _ inferInstance)
  have hp : IsGrpPullback Q.B B f (β.hom.left ≫ b) :=
    ((isGrpPullback_of_iso β).comp hb).congr (Category.id_comp _) rfl
  subst e
  have key : ∀ (F : G.left ⟶ B.left) (_ : F = Q.q.left ≫ β.hom.left ≫ b) hw w, IsCPMap P M f F hw w →
      ∃ v, IsCPMap D.M M f _ hp.1.w v := by
    rintro _ rfl hw w H
    exact GlobalTheory.isCPMap_descends _ _ f X G Q P D B M _ hp.1.w hw w
      (fun T x y => Over.OverMorphism.ext (hp.2 T x y _ _ rfl rfl).symm) H
  obtain ⟨v, hv⟩ := key _ (Category.assoc _ _ _) _ _ H
  exact pol_pull hp M.L.isLB D.M.L.isLB ⟨v, hv.gen⟩ hM
end GlobalTheory.ClosedPol
