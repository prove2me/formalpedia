-- Prove2me | solution 1 for GlobalTheory.GLm.Cell.bM_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:33:22.701397+00:00
-- url     : https://prove2.me/submissions/f5583a00-1612-4f5c-9b69-ad2bf8bdc2ff

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_60.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockParabolicUnitriangularSubgroupsGLnPrimeFiel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MackeyCellTermOfBlockSizes
import Theorems.hex_05.hex_1c.Thm_GlobalTheory_GLm_Cell_mt_ext
import Theorems.hex_dd.hex_40.Thm_GlobalTheory_GLm_Cell_entN_tl
import Theorems.hex_95.hex_0d.Thm_GlobalTheory_GLm_Cell_entN_br
import Theorems.hex_3c.hex_cf.Thm_GlobalTheory_GLm_Cell_entN_cj
import Theorems.hex_84.hex_0a.Thm_GlobalTheory_GLm_Cell_Ov_tt
import Theorems.hex_52.hex_57.Thm_GlobalTheory_GLm_Cell_Ov_bt
import Theorems.hex_df.hex_67.Thm_GlobalTheory_GLm_Cell_Ov_bb
import Theorems.hex_08.hex_bf.Thm_GlobalTheory_GLm_Cell_entN_bM
import Theorems.hex_1b.hex_cb.Thm_GlobalTheory_GLm_Cell_sig_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_29.Thm_GlobalTheory_GLm_ParBasic_inPar_iff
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Cell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GLm.Cell
theorem _root_.solution {p q r s : ℕ} {z : Mt g (p + q)} {z' : Mt g (r + s)} {t : Mt g (p + r)} {t' : Mt g (q + s)}
    (E : Fin p → Fin s → ZMod g) {y₁ : Mt g p} {y₂ : Mt g r} {y₃ : Mt g q} {y₄ : Mt g s}
    (hz : Ov p q z y₁ y₃) (hz' : Ov r s z' y₂ y₄) (ht : Ov p r t y₁ y₂) (ht' : Ov q s t' y₃ y₄) :
    Ov (p + q) (r + s) (bM p q r s z z' t t' E) z z' ∧
    Ov (p + r) (q + s) (cj (p + r) (p + q) p (bM p q r s z z' t t' E)) t t' ∧
    cor p q r s (bM p q r s z z' t t' E) = E := by
  have hs : ∀ j, j < p + q + (r + s) → sigI (p + r) (p + q) p j < p + q + (r + s) := by
    intro j hj; simp only [sigI]; split_ifs <;> omega
  refine ⟨⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩, ⟨(inPar_iff _).2 ?_, mt_ext ?_, mt_ext ?_⟩, ?_⟩
  · intro u v hv hu hn
    rw [entN_bM _ _ _ _ _ hn (by omega), bld, if_neg (by omega), if_pos hv]
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_bM _ _ _ _ _ (by omega) (by omega), bld, if_pos hu, if_pos hv]
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_bM _ _ _ _ _ (by omega) (by omega), bld, if_neg (by omega), if_neg (by omega)]
    congr 1 <;> omega
  · intro u v hv hu hn
    rw [entN_cj _ _ _ _ hn (by omega), entN_bM _ _ _ _ _ (hs _ hn) (hs _ (by omega))]
    obtain ⟨u', hu', cu⟩ := sig_cases p q r u
    obtain ⟨v', hv', cv⟩ := sig_cases p q r v
    rw [hu', hv', bld]
    split_ifs <;> first | rfl | omega | (apply hz.z <;> omega) | (apply hz'.z <;> omega)
  · intro u v hu hv
    rw [entN_tl _ hu hv, entN_cj _ _ _ _ (by omega) (by omega),
      entN_bM _ _ _ _ _ (hs _ (by omega)) (hs _ (by omega))]
    obtain ⟨u', hu', cu⟩ := sig_cases p q r u
    obtain ⟨v', hv', cv⟩ := sig_cases p q r v
    rw [hu', hv', bld]
    split_ifs <;> first | omega | (apply hz.tt ht <;> omega) | (symm; apply ht.z <;> omega) | (symm; apply ht.bt hz' <;> omega) | (congr 1 <;> omega)
  · intro u v hu hv
    rw [entN_br _ hu hv, entN_cj _ _ _ _ (by omega) (by omega),
      entN_bM _ _ _ _ _ (hs _ (by omega)) (hs _ (by omega))]
    obtain ⟨u', hu', cu⟩ := sig_cases p q r (p + r + u)
    obtain ⟨v', hv', cv⟩ := sig_cases p q r (p + r + v)
    rw [hu', hv', bld]
    split_ifs <;> first | omega | (apply hz.bt ht' <;> omega) | (symm; apply ht'.z <;> omega) | (apply hz'.bb ht' <;> omega) | (congr 1 <;> omega)
  · funext u v
    have := u.2
    have := v.2
    rw [cor, entN_bM _ _ _ _ _ (by omega) (by omega), bld, if_pos (by omega), if_neg (by omega), if_pos u.2,
      if_neg (by omega)]
    simp [entR]
end GlobalTheory.GLm.Cell
