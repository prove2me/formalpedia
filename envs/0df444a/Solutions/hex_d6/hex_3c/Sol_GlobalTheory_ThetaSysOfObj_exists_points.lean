-- Prove2me | solution 1 for GlobalTheory.ThetaSysOfObj.exists_points
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:09:07.05135+00:00
-- url     : https://prove2.me/submissions/5583a549-1b15-42aa-8950-0ce169aa6ec1

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_1e.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevelStatement
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_58.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSymLiftGlobal
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_a9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsBigThetaSysWithAction
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e1.hex_2e.Thm_GlobalTheory_SymBaseChange_pushPt_injective
import Theorems.hex_cf.hex_6e.Thm_GlobalTheory_ThetaCoord_lab_pow
import Theorems.hex_1d.hex_9e.Thm_GlobalTheory_ThetaObjPull_map_linComb
import Theorems.hex_0b.hex_f0.Thm_GlobalTheory_ThetaPtUp_lab_pow
import Theorems.hex_96.hex_fe.Thm_GlobalTheory_ThetaPtUp_map_linComb
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models GlobalTheory.ZM
open Classical
open GlobalTheory GlobalTheory.ThetaSysOfObj
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH GlobalTheory.SymBaseChange
namespace GlobalTheory.ThetaSysOfObj
theorem _root_.solution {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {R : Type} [CommRing R] {g k : ℕ}
    {J : Type} {b : TBase o k} {s : Sp R ⟶ Sp o} (u : TObj g k J b s) (S : ThetaSys o Ω) (ρ : S.Real) (hg : S.g = g)
    {f : Sp S.R ⟶ Sp R} {φ : ρ.P.A.left ⟶ u.A.left} (hp : IsGrpPullback ρ.P.A u.A f φ)
    (h : ∀ (i : Fin S.g) (i₁ i₂ : Fin (2 * g)), (i₁ : ℕ) = i → (i₂ : ℕ) = i + g →
      (ρ.pt (Pi.single (.inl i) 1)).left ≫ φ = f ≫ (u.pt i₁ ^ (S.r * S.N)).left ∧
      (ρ.pt (Pi.single (.inr i) 1)).left ≫ φ = f ≫ (u.pt i₂ ^ (S.r * S.N)).left) :
    ∃ (x : Ix g k → (baseOver (Sp S.R) ⟶ ρ.P.A)) (a : Ix g k → S.Gam),
      (∀ i, x i ^ (S.r * S.N) = ρ.pt (a i)) ∧ (∀ i, (x i).left ≫ φ = f ≫ (u.lab i).left) ∧ ∀ i, x i ^ k = 1 := by
  have := ρ.P.isAb.comm
  let w : Over.mk ((baseOver (Sp S.R)).hom ≫ f) ⟶ baseOver (Sp R) :=
    Over.homMk f ((Category.comp_id _).trans (Category.id_comp _).symm)
  let y : Fin (2 * g) → (baseOver (Sp S.R) ⟶ ρ.P.A) := fun i =>
    Over.homMk (hp.1.lift (f ≫ (u.pt i).left) (𝟙 _) (by rw [Category.assoc, Over.w]; simp)) (hp.1.lift_snd _ _ _)
  have hy : ∀ i, pushHom hp _ (y i) = preHom w (u.pt i) := fun i => Over.OverMorphism.ext (hp.1.lift_fst _ _ _)
  have hx : ∀ c : Ix g k, pushHom hp _ (linComb y fun i => (c i).val) = preHom w (u.lab c) := fun c => by
    rw [TObj.lab, ThetaPtUp.map_linComb, ThetaPtUp.map_linComb, funext hy]
  have key : ∀ i a, (ρ.pt a).left ≫ φ = f ≫ (u.pt i ^ (S.r * S.N)).left → y i ^ (S.r * S.N) = ρ.pt a := fun i a e => by
    apply pushPt_injective hp
    refine (map_pow (pushHom hp _) _ _).trans ?_
    rw [hy, ← map_pow]
    exact Over.OverMorphism.ext e.symm
  have hy' : ∀ i, ∃ a, y i ^ (S.r * S.N) = ρ.pt a := fun i => by
    rcases lt_or_ge (i : ℕ) g with hi | hi
    · exact ⟨_, key i _ (h ⟨i, by omega⟩ i ⟨i + g, by omega⟩ rfl rfl).1⟩
    · exact ⟨_, key i _ (h ⟨i - g, by omega⟩ ⟨i - g, by omega⟩ i rfl (by simp only; omega)).2⟩
  let Q : Submonoid (baseOver (Sp S.R) ⟶ ρ.P.A) :=
    { carrier := {z | ∃ a, z ^ (S.r * S.N) = ρ.pt a}
      mul_mem' := fun {z z'} ⟨a, ha⟩ ⟨a', ha'⟩ => ⟨a + a', by rw [mul_pow, ha, ha', ρ.pt_add]⟩
      one_mem' := ⟨0, by
        have e := ρ.pt_add 0 0
        rw [add_zero] at e
        rw [one_pow, mul_eq_left.1 e.symm]⟩ }
  have hQ : ∀ c : Ix g k, (linComb y fun i => (c i).val) ∈ Q := fun c =>
    Q.list_prod_mem fun z hz => by
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hz
      exact Q.pow_mem (hy' i) _
  choose a ha using hQ
  refine ⟨_, a, ha, fun c => congrArg (fun z => z.left) (hx c), fun c => pushPt_injective hp ?_⟩
  refine (map_pow (pushHom hp _) _ _).trans (Eq.trans ?_ (map_one (pushHom hp _)).symm)
  rw [hx, ← map_pow, ThetaPtUp.lab_pow, map_one]
end GlobalTheory.ThetaSysOfObj
