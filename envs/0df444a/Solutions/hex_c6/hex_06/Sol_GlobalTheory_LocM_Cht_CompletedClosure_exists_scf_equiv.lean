-- Prove2me | solution 1 for GlobalTheory.LocM.Cht.CompletedClosure.exists_scf_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T14:18:02.118605+00:00
-- url     : https://prove2.me/submissions/8a69802c-b28d-4fc8-b7de-175b595a0803

import Mathlib
import Definitions.hex_1c.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankEqZeroIff
import Definitions.hex_e6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsEmbeddingCompleteAlgClosedFixedCarrier
import Definitions.hex_63.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsDiscreteValuationRingIntO
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_41.hex_a4.Thm_ReciprocityTheory_CA_DepthGE_of_ringEquiv
import Theorems.hex_2c.hex_d9.Thm_ReciprocityTheory_CA_IsCM_of_ringEquiv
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
open IsLocalRing Cardinal
open Formalism.MainNotions.DIV.Cons (SCF intO BigT)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht GlobalTheory.LocM.Cht.CompletedClosure
namespace GlobalTheory.LocM.Cht.CompletedClosure
theorem _root_.solution {p : ℕ} {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C]
    [CompleteSpace C] [IsAlgClosed C] [CharZero C] (hp : ‖(p : C)‖ = (p : ℝ)⁻¹) (hC : #C ≤ 𝔠) :
    ∃ (D : SCF p) (e : C →+* ↥D.S), (∀ x, ‖e x‖ = ‖x‖) ∧ Function.Surjective e := by
  have hle : #C ≤ #BigT := by
    refine hC.trans ?_
    rw [mk_set, mk_set, mk_real]
    exact (cantor _).le.trans (cantor _).le
  obtain ⟨j⟩ := (Cardinal.le_def _ _).1 hle
  let S : Set BigT := Set.range j
  let e : S ≃ C := (Equiv.ofInjective j j.injective).symm
  letI : Field S := e.field
  let r : S ≃+* C := e.ringEquiv
  letI : NormedField S := NormedField.induced S C r r.injective
  have hn : ∀ x : S, ‖x‖ = ‖r x‖ := fun _ => rfl
  have hn' : ∀ x : C, ‖r.symm x‖ = ‖x‖ := fun x => by rw [hn, r.apply_symm_apply]
  letI : NontriviallyNormedField S :=
    { (inferInstance : NormedField S) with
      non_trivial := by
        obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := C)
        exact ⟨r.symm x, (hn' x).symm ▸ hx⟩ }
  haveI : IsUltrametricDist S :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => by
      rw [hn, hn, hn, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  haveI : IsAlgClosed S := IsAlgClosed.of_ringEquiv C S r.symm
  have hiso : Isometry r := AddMonoidHomClass.isometry_of_norm r fun x => (hn x).symm
  haveI : CompleteSpace S :=
    (hiso.isUniformInducing.completeSpace_congr r.surjective).2 inferInstance
  haveI : CharZero S := charZero_of_injective_ringHom (f := r.symm.toRingHom) r.symm.injective
  exact ⟨{ S := S, norm_p := by rw [hn, map_natCast, hp] }, r.symm.toRingHom, hn', r.symm.surjective⟩
end GlobalTheory.LocM.Cht.CompletedClosure
