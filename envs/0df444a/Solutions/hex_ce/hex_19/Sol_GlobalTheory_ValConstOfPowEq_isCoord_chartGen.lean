-- Prove2me | solution 1 for GlobalTheory.ValConstOfPowEq.isCoord_chartGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:13:54.683722+00:00
-- url     : https://prove2.me/submissions/fe89a95f-de05-4490-b7d2-adcdb19c9316

import Mathlib
import Definitions.hex_9f.hex_6e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SpecialFibreUnits
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_b5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationConstantOfPowerEq
import Theorems.hex_3c.hex_31.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_res__bbd3ff5db6f5
import Theorems.hex_db.hex_a5.Thm_P2M_GlobalTheory_ValConstOfPowEq_res_pullU_res__21de8be184cf
import Theorems.hex_72.hex_30.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_comp
import Theorems.hex_6a.hex_62.Thm_GlobalTheory_ValConstOfPowEq_res_pullU_congr
import Theorems.hex_4a.hex_ee.Thm_GlobalTheory_ValConstOfPowEq_pull_g
import Theorems.hex_59.hex_77.Thm_P2M_GlobalTheory_ValConstOfPowEq_constUnit_id__SpecIso_d3f27f63fc9a
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.IndefiniteRowSideFullHecke.SpecialFibreUnits GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ValConstOfPowEq
noncomputable section
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {Z : Scheme.{0}} {f : Z ⟶ Spec (.of O)}
namespace GlobalTheory.ValConstOfPowEq
theorem _root_.solution {R C : Type} [CommRing R] [Field C] [Algebra R C] (D : LB Z)
    (sig : (D.pull (genericι f)).Gen) (hsig : sig.IsGen) (ybar : Spec (.of R) ⟶ Z)
    (y : Spec (.of C) ⟶ genericFibre f)
    (hy : y ≫ genericι f = Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar)
    (j₀ : D.ι) (hj₀ : ybar ⁻¹ᵁ D.U j₀ = ⊤) :
    IsCoord f D sig ybar y (chartGen D ybar j₀ hj₀)
      (Units.map (Scheme.ΓSpecIso (.of C)).hom.hom.toMonoidHom
        (res (top_le_generic D ybar y hy j₀ hj₀) (pullU y _ (sig.s (fun _ => j₀))))) := by
  intro j W h₁ h₂
  rw [constUnit_id_ΓSpecIso, res_res']
  have htop := top_le_generic D ybar y hy j₀ hj₀
  have hW : W ≤ y ⁻¹ᵁ ((D.pull (genericι f)).U j ⊓ (D.pull (genericι f)).U (fun _ => j₀)) :=
    fun p hp => ⟨h₁ hp, htop trivial⟩
  have a := congrArg (fun x => res hW (pullU y _ x)) (hsig j (fun _ => j₀))
  simp only [map_mul] at a
  have hle : (D.pull ybar).U j ≤ ybar ⁻¹ᵁ (D.U (j PUnit.unit) ⊓ D.U j₀) := fun x hx =>
    ⟨LB.wchart_le D (fun _ => ybar) j PUnit.unit hx, show x ∈ ybar ⁻¹ᵁ D.U j₀ by rw [hj₀]; trivial⟩
  have hD : W ≤ (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar) ⁻¹ᵁ (D.U (j PUnit.unit) ⊓ D.U j₀) :=
    h₂.trans ((Spec.map (CommRingCat.ofHom (algebraMap R C))).preimage_mono hle)
  have kA : (D.pull (genericι f)).U j ⊓ (D.pull (genericι f)).U (fun _ => j₀) ≤
      genericι f ⁻¹ᵁ (D.U (j PUnit.unit) ⊓ D.U j₀) :=
    le_inf (inf_le_left.trans (LB.wchart_le D (fun _ => genericι f) j PUnit.unit))
      (inf_le_right.trans (LB.wchart_le D (fun _ => genericι f) (fun _ => j₀) PUnit.unit))
  have hB : W ≤ y ⁻¹ᵁ (genericι f ⁻¹ᵁ (D.U (j PUnit.unit) ⊓ D.U j₀)) := hW.trans (y.preimage_mono kA)
  have sA : res hW (pullU y _ ((D.pull (genericι f)).g j (fun _ => j₀))) =
      res hW (pullU y _ (res kA (pullU (genericι f) _ (D.g (j PUnit.unit) j₀)))) :=
    congrArg (fun x => res hW (pullU y _ x)) (pull_g D (genericι f) j (fun _ => j₀))
  have sB : res hW (pullU y _ (res kA (pullU (genericι f) _ (D.g (j PUnit.unit) j₀)))) =
      res hB (pullU y _ (pullU (genericι f) _ (D.g (j PUnit.unit) j₀))) :=
    res_pullU_res' y kA hW _
  have sC : res hB (pullU y _ (pullU (genericι f) _ (D.g (j PUnit.unit) j₀))) =
      res hD (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar) _ (D.g (j PUnit.unit) j₀)) :=
    (res_pullU_comp y (genericι f) _ hB _).trans (res_pullU_congr hy _ hB hD _)
  have sD : res hD (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ ybar) _ (D.g (j PUnit.unit) j₀)) =
      res h₂ (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) _
        (res hle (pullU ybar _ (D.g (j PUnit.unit) j₀)))) :=
    (res_pullU_comp (Spec.map (CommRingCat.ofHom (algebraMap R C))) ybar _ hD _).symm.trans
      (res_pullU_res' _ hle h₂ _).symm
  have e1 : res hW (pullU y _ ((D.pull (genericι f)).g j (fun _ => j₀))) =
      res h₂ (pullU (Spec.map (CommRingCat.ofHom (algebraMap R C))) _ ((chartGen D ybar j₀ hj₀).s j)) :=
    sA.trans (sB.trans (sC.trans sD))
  have e2 : res hW (pullU y _ (res inf_le_right (sig.s (fun _ => j₀)))) =
      res (le_top.trans htop) (pullU y _ (sig.s (fun _ => j₀))) := res_pullU_res' _ _ _ _
  have e0 : res hW (pullU y _ (res inf_le_left (sig.s j))) = res h₁ (pullU y _ (sig.s j)) :=
    res_pullU_res' _ _ _ _
  rw [e0, e1, e2] at a
  rw [a, mul_comm]
end GlobalTheory.ValConstOfPowEq
