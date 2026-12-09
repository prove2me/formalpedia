-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.sizes_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-09T20:41:05.308507+00:00
-- url     : https://prove2.me/submissions/9ebe540f-3c25-4bb1-abfa-da117ec985c1

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Theorems.hex_1a.hex_1a.Thm_Formalism_MainNotions_Proposition5Numerics_card_TL_eq
import Theorems.hex_ab.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_lg_le_four
import Theorems.hex_78.hex_3c.Thm_Formalism_MainNotions_Proposition5Numerics_lg_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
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
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (Dt : SignedChainData p O r J) (N k : ℕ) (a : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r) (hrk : r ≤ k)
    (hcard : Fintype.card (TL J Dt.nL r) ≤ N) (hnch : ∀ j, Dt.nch j = Dt.nL j + 1)
    (hd : ∀ x, (Dt.d x : ℝ) ≤ 2 * a) (ha2 : 2 ≤ a) (hpa : (p : ℝ) ≤ a) (h4N : 4 * (N : ℝ) ≤ a) (hra : (r : ℝ) ≤ a) :
    0 ≤ Dt.kp ∧ Dt.Dm + Dt.Dl + 3 * Dt.kp ≤ 20 * ((N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hrkR : (r : ℝ) ≤ k := by exact_mod_cast hrk
  have hk1 : (1 : ℝ) ≤ k := le_trans hrR hrkR
  have hL1 : 1 ≤ Real.logb p a := by
    rw [← Real.logb_self_eq_one hp1]
    exact Real.logb_le_logb_of_le hp1 (by linarith) hpa
  have hcardR : (Fintype.card (TL J Dt.nL r) : ℝ) ≤ N := by exact_mod_cast hcard
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha0 : (0 : ℝ) < a := by linarith
  have h4 : 4 ≤ a ^ 2 := by nlinarith
  have ha3 : 4 * a ≤ a ^ 3 := by
    have := mul_le_mul_of_nonneg_left h4 ha0.le
    nlinarith
  have ha3' : a ^ 2 + a ≤ a ^ 3 := by
    have h5 : a ≤ a ^ 2 - a := by nlinarith
    have := mul_le_mul_of_nonneg_left h5 ha0.le
    nlinarith
  have hlgd : ∀ x, lg p r (Dt.d x) ≤ 4 * Real.logb p a := by
    intro x
    apply lg_le_four p r _ a hp hr hpa
    have := hd x
    linarith
  have hsumd : ((∑ x, Dt.d x : ℕ) : ℝ) ≤ (Fintype.card (TL J Dt.nL r) : ℝ) * (2 * a) := by
    push_cast
    calc ∑ x, (Dt.d x : ℝ) ≤ ∑ _x : TL J Dt.nL r, 2 * a := Finset.sum_le_sum (fun x _ => hd x)
      _ = _ := by simp
  have hlgS : lg p r (2 * ∑ x, Dt.d x) ≤ 4 * Real.logb p a := by
    apply lg_le_four p r _ a hp hr hpa
    have h1 : ((2 * ∑ x, Dt.d x : ℕ) : ℝ) ≤ a ^ 2 := by
      have e : ((2 * ∑ x, Dt.d x : ℕ) : ℝ) = 2 * ((∑ x, Dt.d x : ℕ) : ℝ) := by push_cast; ring
      rw [e]
      have h6 : (Fintype.card (TL J Dt.nL r) : ℝ) * (2 * a) ≤ N * (2 * a) :=
        mul_le_mul_of_nonneg_right hcardR (by linarith)
      have h7 : 4 * (N : ℝ) * a ≤ a * a := mul_le_mul_of_nonneg_right h4N ha0.le
      nlinarith
    linarith
  have heP0 : 0 ≤ Dt.eP := by
    unfold SignedChainData.eP
    exact mul_nonneg (by positivity) (lg_nonneg p r _ hp hr)
  have heP : Dt.eP ≤ 4 * (k : ℝ) ^ 2 * Real.logb p a := by
    unfold SignedChainData.eP
    have : (r : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [lg_nonneg p r (2 * ∑ x, Dt.d x) hp hr]
  have hkp0 : 0 ≤ Dt.kp := by
    unfold SignedChainData.kp kap
    exact Finset.sum_nonneg (fun x _ => mul_nonneg (by positivity) (lg_nonneg p r _ hp hr))
  have hkp : Dt.kp ≤ 4 * N * (k : ℝ) ^ 2 * Real.logb p a := by
    unfold SignedChainData.kp kap
    calc ∑ x, (r : ℝ) * lg p r (Dt.d x) ≤ ∑ _x : TL J Dt.nL r, (k : ℝ) * (4 * Real.logb p a) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul hrkR (hlgd x) (lg_nonneg p r _ hp hr) (by linarith))
      _ = (Fintype.card (TL J Dt.nL r) : ℝ) * ((k : ℝ) * (4 * Real.logb p a)) := by simp
      _ ≤ N * ((k : ℝ) * (4 * Real.logb p a)) :=
          mul_le_mul_of_nonneg_right hcardR (mul_nonneg (by linarith) (by linarith))
      _ = (4 * N * Real.logb p a) * (k : ℝ) := by ring
      _ ≤ (4 * N * Real.logb p a) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (mul_nonneg (by norm_num) hN0) (by linarith))
      _ = 4 * N * (k : ℝ) ^ 2 * Real.logb p a := by ring
  have hcTL : (Fintype.card (TL J Dt.nL r) : ℝ) = ∑ j : ZMod J, ((Dt.nL j : ℝ) + r) := by
    rw [card_TL_eq]; push_cast; rfl
  have hnch : ((∑ j, Dt.nch j : ℕ) : ℝ) ≤ N := by
    push_cast
    simp only [hnch]
    push_cast
    calc ∑ j : ZMod J, ((Dt.nL j : ℝ) + 1) ≤ ∑ j : ZMod J, ((Dt.nL j : ℝ) + r) :=
          Finset.sum_le_sum (fun j _ => by linarith)
      _ ≤ N := by rw [← hcTL]; exact hcardR
  have hJr : (J : ℝ) * ((r : ℝ) - 1) ≤ N := by
    calc (J : ℝ) * ((r : ℝ) - 1) ≤ ∑ j : ZMod J, ((Dt.nL j : ℝ) + r) := by
          have : ∑ j : ZMod J, ((Dt.nL j : ℝ) + r) ≥ ∑ _j : ZMod J, (r : ℝ) :=
            Finset.sum_le_sum (fun j _ => by have := Nat.cast_nonneg (α := ℝ) (Dt.nL j); linarith)
          simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at this
          nlinarith
      _ ≤ N := by rw [← hcTL]; exact hcardR
  refine ⟨hkp0, ?_⟩
  unfold SignedChainData.Dm SignedChainData.Dl
  have hJr0 : (0 : ℝ) ≤ (J : ℝ) * ((r : ℝ) - 1) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have hD1 : ((∑ j, Dt.nch j : ℕ) : ℝ) * Dt.eP ≤ N * (4 * (k : ℝ) ^ 2 * Real.logb p a) :=
    mul_le_mul hnch heP heP0 hN0
  have hD2 : (J : ℝ) * ((r : ℝ) - 1) * Dt.eP ≤ N * (4 * (k : ℝ) ^ 2 * Real.logb p a) :=
    mul_le_mul hJr heP heP0 hN0
  nlinarith
end Formalism.MainNotions.Proposition5Numerics
