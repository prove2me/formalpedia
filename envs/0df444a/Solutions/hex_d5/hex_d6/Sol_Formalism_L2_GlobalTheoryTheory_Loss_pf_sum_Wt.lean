-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Loss.pf_sum_Wt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:31:18.626062+00:00
-- url     : https://prove2.me/submissions/0e18fcc9-89b3-475d-9d56-8fbdac7e30f4

import Definitions.hex_f3.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_SuppSat
import Definitions.hex_9e.hex_67.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSaa
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_3d.hex_9d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_GenericFramesLetters
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Theorems.hex_7c.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_winA_eq
import Theorems.hex_52.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_winB_eq
import Theorems.hex_d4.hex_2d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_cast_val
import Theorems.hex_23.hex_6d.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_aO_mem
import Theorems.hex_2d.hex_b4.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_bO_mem
import Theorems.hex_cf.hex_9f.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_box_at
import Theorems.hex_90.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_Loss_pf_box_off
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_15.hex_76.Thm_Formalism_MainNotions_Lnk_winA
import Theorems.hex_2c.hex_0e.Thm_Formalism_MainNotions_Lnk_winB
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Loss
open Formalism.BasicNotions Formalism.MainNotions
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} {i0 : Fm.Ix x}
namespace Formalism.L2.GlobalTheoryTheory.Loss
theorem _root_.solution (hx : Fm.x1 < x) (F : (G.HH (Fm.D x i0) → ℤ) → (G.HH (Fm.D x i0) → ℤ) → ℝ) :
    ∑ o : Lnk.Wt Fm x i0, F (aO o) (bO o) =
      ∑ a ∈ G.box (Fm.D x i0) (G.winA (Fm.D x i0) (Fm.L x i0).sc),
        ∑ b ∈ G.box (Fm.D x i0) (G.winB (Fm.D x i0) Fm.GK (Fm.L x i0).sc), F a b := by
  classical
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun o _ => (aO o, bO o)) ?_ ?_ ?_ ?_
  · intro o _
    exact Finset.mem_product.2 ⟨pf_aO_mem o, pf_bO_mem hx o⟩
  · intro o _ o' _ h
    have h1 : aO o = aO o' := congrArg Prod.fst h
    have h2 : bO o = bO o' := congrArg Prod.snd h
    funext τ
    obtain ⟨n, hn⟩ := τ
    have e1 := congrFun h1 ((Fm.D x i0).R.ofNat n)
    have e2 := congrFun h2 ((Fm.D x i0).R.ofNat n)
    unfold aO Lnk.avOf at e1
    unfold bO Lnk.bvOf at e2
    simp only [pf_cast_val hn, dif_pos hn] at e1 e2
    exact Prod.ext (Subtype.ext e1) (Subtype.ext e2)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.1 hab
    simp only at ha hb
    refine ⟨fun τ => (⟨a ((Fm.D x i0).R.ofNat τ.1), by rw [pf_winA_eq]; exact pf_box_at ha τ.2⟩,
      ⟨b ((Fm.D x i0).R.ofNat τ.1), by rw [pf_winB_eq hx]; exact pf_box_at hb τ.2⟩), Finset.mem_univ _, ?_⟩
    refine Prod.ext ?_ ?_
    · funext t
      dsimp only
      unfold aO Lnk.avOf
      by_cases h : t.val ∈ Fm.TTn x
      · rw [dif_pos h]
        show a ((Fm.D x i0).R.ofNat t.val) = a t
        rw [(Fm.D x i0).R.toFrame.ofNat_val]
      · rw [dif_neg h, pf_box_off ha h]
    · funext t
      dsimp only
      unfold bO Lnk.bvOf
      by_cases h : t.val ∈ Fm.TTn x
      · rw [dif_pos h]
        show b ((Fm.D x i0).R.ofNat t.val) = b t
        rw [(Fm.D x i0).R.toFrame.ofNat_val]
      · rw [dif_neg h, pf_box_off hb h]
  · intro o _
    rfl
end Formalism.L2.GlobalTheoryTheory.Loss
