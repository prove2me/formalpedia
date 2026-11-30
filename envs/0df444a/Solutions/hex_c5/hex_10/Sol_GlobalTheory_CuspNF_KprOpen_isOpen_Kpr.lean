-- Prove2me | solution 1 for GlobalTheory.CuspNF.KprOpen.isOpen_Kpr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:59:13.705104+00:00
-- url     : https://prove2.me/submissions/190db440-703b-42c6-ac03-70fc4c2657f5

import Mathlib
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DifferentiableAtChart
import Definitions.hex_9b.hex_68.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsOpenOhat
import Theorems.hex_2f.hex_b7.Thm_GlobalTheory_CuspNF_KprOpen_mem_map_ker
import Theorems.hex_6f.hex_bd.Thm_GlobalTheory_CuspNF_KprOpen_isOpen_Ohat
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_1c.hex_b4.Thm_GlobalTheory_CuspNF_CG_hasCentChar_mk
import Theorems.hex_e0.hex_70.Thm_GlobalTheory_CuspNF_CG_hasFixed_mk
import Theorems.hex_25.hex_fc.Thm_GlobalTheory_CuspNF_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspNF.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspNF.CG.hasFixed_mk
attribute [local simp] GlobalTheory.CuspNF.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspNF Matrix Topology
open GlobalTheory GlobalTheory.CuspNF GlobalTheory.CuspNF.KprOpen
namespace GlobalTheory.CuspNF.KprOpen
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (a M : ℕ), 0 < M →
    IsOpen (GlobalTheory.CuspNF.Kpr E a M : Set (GL (Fin a) (GlobalTheory.CuspRep.Af E))) := by
  intro E _ _ a M hM
  have hO := isOpen_Ohat E
  set c : GlobalTheory.CuspRep.Af E := algebraMap E (GlobalTheory.CuspRep.Af E) (M : E)⁻¹ with hc
  have hcM : c * (M : GlobalTheory.CuspRep.Af E) = 1 := by
    rw [hc, ← map_natCast (algebraMap E (GlobalTheory.CuspRep.Af E)), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hM.ne'), map_one]
  have c1 : ∀ i j, Continuous fun g : GL (Fin a) (GlobalTheory.CuspRep.Af E) => (g : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j := fun i j =>
    Units.continuous_val.matrix_elem i j
  have c2 : ∀ i j, Continuous fun g : GL (Fin a) (GlobalTheory.CuspRep.Af E) => ((g⁻¹ : GL (Fin a) (GlobalTheory.CuspRep.Af E)) : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j := fun i j =>
    Units.continuous_coe_inv.matrix_elem i j
  let U : Set (GL (Fin a) (GlobalTheory.CuspRep.Af E)) := ⋂ i, ⋂ j,
    ((fun g : GL (Fin a) (GlobalTheory.CuspRep.Af E) => (g : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j) ⁻¹' (Ohat E) ∩
      (fun g : GL (Fin a) (GlobalTheory.CuspRep.Af E) => ((g⁻¹ : GL (Fin a) (GlobalTheory.CuspRep.Af E)) : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j) ⁻¹' (Ohat E) ∩
      (fun g : GL (Fin a) (GlobalTheory.CuspRep.Af E) => ((g : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j - (1 : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j) * c) ⁻¹' (Ohat E))
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    ((hO.preimage (c1 i j)).inter (hO.preimage (c2 i j))).inter
      (hO.preimage (((c1 i j).sub continuous_const).mul continuous_const))
  have h1U : (1 : GL (Fin a) (GlobalTheory.CuspRep.Af E)) ∈ U := by
    have h1 : ∀ i j, (1 : Matrix (Fin a) (Fin a) (GlobalTheory.CuspRep.Af E)) i j ∈ Ohat E := fun i j => by
      by_cases h : i = j
      · rw [h, Matrix.one_apply_eq]; exact one_mem _
      · rw [Matrix.one_apply_ne h]; exact zero_mem _
    refine Set.mem_iInter₂.2 fun i j => ⟨⟨h1 i j, ?_⟩, ?_⟩
    · simpa using h1 i j
    · simp
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (hU.mem_nhds h1U) fun g hg => ?_)
  have hg' := Set.mem_iInter₂.1 hg
  refine mem_map_ker (Ohat E) (M : Ohat E) g (fun i j => (hg' i j).1.1) (fun i j => (hg' i j).1.2)
    fun i j => ⟨_, (hg' i j).2, ?_⟩
  rw [mul_assoc, Subring.coe_natCast, hcM, mul_one]
end GlobalTheory.CuspNF.KprOpen
