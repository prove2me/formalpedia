-- Prove2me | solution 1 for GlobalTheory.AmpModel.exists_ample
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:59:46.14242+00:00
-- url     : https://prove2.me/submissions/bc1f05b7-540a-49c0-a692-7027bc1d3e0d

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_0c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LinearIndependentOfDetMemNonZeroDivisors
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_c6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsHeckeQuotientTriple
import Definitions.hex_7e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardZerosOnTorsionLeOfSymmetricVeryAmple
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_b2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOfValFGeneric
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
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
import Theorems.hex_7a.hex_09.Thm_GlobalTheory_TorsionZero_nonzeroLocus_secOne
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_e0.hex_4f.Thm_GlobalTheory_exists_sec_oneTerm
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.AmpModel
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.AmpModel
theorem _root_.solution (M : RatModel o Ω) {I : Type} (U : I → M.Z.Opens) (u : I → Ω) (hcov : ∀ z, ∃ i, z ∈ U i)
    (haff : ∀ i, IsAffineOpen (U i)) (hne : ∀ i, (U i : Set M.Z).Nonempty) (hu : ∀ i, u i ≠ 0)
    (hreg : ∀ i j, ∀ z ∈ U i, u j / u i ∈ M.O z) (hconv : ∀ i j, ∀ z ∈ U i, u i / u j ∈ M.O z → z ∈ U j) :
    ∃ g : ∀ i j, Γ(M.Z, U i ⊓ U j)ˣ, (LB.mk I U g).IsLB ∧
      (∀ z : M.Z, ∃ (d : ℕ) (s : H0 (LB.mk I U g) d), 1 ≤ d ∧ z ∈ nonzeroLocus s ∧ IsAffineOpen (nonzeroLocus s)) ∧
      ∀ i j, M.res _ (M.nonempty_inf (hne i) (hne j)) (g i j).val = u j / u i := by
  have n₂ : ∀ i j, ((U i ⊓ U j : M.Z.Opens) : Set M.Z).Nonempty := fun i j => M.nonempty_inf (hne i) (hne j)
  choose g hg using fun i j => exists_unit M (n₂ i j) (div_ne_zero (hu j) (hu i)) (fun z hz => hreg i j z hz.1)
    (fun z hz => by rw [inv_div]; exact hreg j i z hz.2)
  choose f hf using fun q i => (RatModel.mem_ringOn_iff_exists (hne i)).1 (RatModel.mem_ringOn.2 (hreg i q))
  refine ⟨g, ⟨top_unique fun z _ => TopologicalSpace.Opens.mem_iSup.2 (hcov z), fun i => ?_, fun i j k => ?_⟩,
    fun z => ?_, hg⟩
  · refine Units.ext (M.res_injective _ (hne i) ?_)
    refine (M.res_resG _ (hne i) _).trans ((hg i i).trans ?_)
    rw [div_self (hu i), Units.val_one, map_one]
  · have n₃ := M.nonempty_inf (n₂ i j) (hne k)
    refine Units.ext (M.res_injective _ n₃ ?_)
    refine (map_mul _ _ _).trans ((congrArg₂ (· * ·) ((M.res_resG _ n₃ _).trans (hg i j))
      ((M.res_resG _ n₃ _).trans (hg j k))).trans (Eq.trans ?_ ((M.res_resG _ n₃ _).trans (hg i k)).symm))
    have := hu i
    have := hu j
    field_simp
  · obtain ⟨q, hq⟩ := hcov z
    let s : (LB.mk I U g).Sec := ⟨f q, fun i j => M.res_injective _ (n₂ i j) (by
      refine ((M.res_resG _ (n₂ i j) _).trans ((M.res_apply _ _ _).trans (hf q i))).trans (Eq.trans ?_
        ((map_mul _ _ _).trans (congrArg₂ (· * ·) (hg i j)
          ((M.res_resG _ (n₂ i j) _).trans ((M.res_apply _ _ _).trans (hf q j))))).symm)
      have := hu i
      have := hu j
      field_simp)⟩
    have e : nonzeroLocus s = U q := by
      have key : ∀ i, ∀ y ∈ U i, y ∈ M.Z.basicOpen (f q i) ↔ u i / u q ∈ M.O y := fun i y hy => by
        rw [← RatModel.isUnit_valF_iff hy, RatModel.isUnit_O_iff]
        simp only [hf, inv_div, ne_eq, div_ne_zero (hu q) (hu i), not_false_eq_true, true_and]
      refine le_antisymm (iSup_le fun i y hy => ?_) fun y hy => TopologicalSpace.Opens.mem_iSup.2 ⟨q, ?_⟩
      · have hy' := M.Z.basicOpen_le _ hy
        exact hconv i q y hy' ((key i y hy').1 hy)
      · exact (key q y hy).2 (hreg q q y hy)
    obtain ⟨s', e', -⟩ := exists_sec_oneTerm (LB.mk I U g) (K' := Fin 1) (e' := ((1 : ℕ) : ℤ)) rfl (TorsionZero.secOne s)
    rw [TorsionZero.nonzeroLocus_secOne, e] at e'
    exact ⟨1, s', le_rfl, by rw [e']; exact ⟨hq, haff q⟩⟩
end GlobalTheory.AmpModel
