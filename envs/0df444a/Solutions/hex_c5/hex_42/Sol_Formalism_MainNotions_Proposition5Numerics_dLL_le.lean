-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.dLL_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T06:07:09.418557+00:00
-- url     : https://prove2.me/submissions/208ac5ce-9549-465b-ada4-a42ae55664bd

import Definitions.hex_b6.hex_01.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundReal
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Theorems.hex_fb.hex_01.Thm_Formalism_MainNotions_Proposition5Numerics_LL_gap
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
import Theorems.hex_88.hex_3e.Thm_Formalism_MainNotions_Pf14_fr_le_last
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_0b.hex_c5.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_inj
import Theorems.hex_65.hex_ff.Thm_Formalism_MainNotions_Proposition5Numerics_llPos_mem
import Theorems.hex_2b.hex_a7.Thm_Formalism_MainNotions_Proposition5Numerics_mem_LLset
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
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {TT : Finset (Fin n')} {L₁ L₂ N₁ G' : ℕ}
  {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {J : ℕ} [NeZero J]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (hF : FramesOK TT L₁ L₂ N₁ G' Fr) (hr : 1 ≤ r) (hp : 3 ≤ p) (hL : L₁ ≤ L₂) (Dt : SignedChainData p O r J)
    (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card) (a : ℝ) (ha : 0 ≤ a)
    (hd : ∀ x, (lowP Fr p x : ℝ) * (Dt.d x : ℝ) ≤ 2 * a) (j : ZMod J) :
    (Dt.dLL j : ℝ) ≤ 3 * a * (p : ℝ) ^ (-((Fr.dist (segZ j) (Fr.fr (segZ j) 0) : ℕ) : ℤ) - L₁ - 1) := by
  have hV := hF.2.1
  have hr' : 0 < r := by omega
  set jj := segZ j with hjj
  set D := Fr.dist jj (Fr.fr jj 0) with hD
  have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  set q : ℝ := (p : ℝ)⁻¹ with hq
  have hq0 : 0 ≤ q := inv_nonneg.mpr hp0.le
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hq3 : q ≤ 1 / 3 := by
    rw [hq, one_div]
    exact inv_anti₀ (by norm_num) hpR
  let e : Fin (Dt.nL j) → ℕ := fun l => Fr.dist jj (llPos Fr jj l)
  have hmem : ∀ l : Fin (Dt.nL j), llPos Fr jj l ∈ Fr.LLset jj := fun l =>
    Formalism.MainNotions.Proposition5Numerics.llPos_mem Fr jj l (by rw [← hnL j]; exact l.isLt)
  have a0 := fr_le_last hV jj hr'
  have he : ∀ l : Fin (Dt.nL j), ((e l : ℕ) : ℤ) = Fr.fr jj (r - 1) - llPos Fr jj l := by
    intro l
    have hy := hmem l
    rw [Formalism.MainNotions.Proposition5Numerics.mem_LLset] at hy
    simp only [e, Frames.dist]
    omega
  have hDe : (D : ℤ) = Fr.fr jj (r - 1) - Fr.fr jj 0 := by
    simp only [hD, Frames.dist]
    omega
  have hM : ∀ l : Fin (Dt.nL j), D + L₂ + 1 ≤ e l := by
    intro l
    have h2 := LL_gap hF hr jj _ (hmem l)
    have := he l
    omega
  have hinj : Function.Injective e := by
    intro l l' hll
    have h1 := he l
    have h2 := he l'
    rw [hll] at h1
    have : llPos Fr jj l = llPos Fr jj l' := by omega
    exact Fin.ext (Formalism.MainNotions.Proposition5Numerics.llPos_inj Fr jj l l'
      (by rw [← hnL j]; exact l.isLt) (by rw [← hnL j]; exact l'.isLt) this)
  have hterm : ∀ l : Fin (Dt.nL j), (Dt.d ⟨j, Sum.inl l⟩ : ℝ) ≤ 2 * a * q ^ (e l) := by
    intro l
    have h := hd ⟨j, Sum.inl l⟩
    have hl : (lowP Fr p (⟨j, Sum.inl l⟩ : TL J Dt.nL r) : ℝ) = (p : ℝ) ^ (e l) := by
      simp only [lowP, posTL, e, jj]
      push_cast
      rfl
    rw [hl] at h
    have hpe : (0 : ℝ) < (p : ℝ) ^ (e l) := pow_pos hp0 _
    rw [hq, inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpe]
    linarith
  have hsum : (Dt.dLL j : ℝ) ≤ 2 * a * ∑ k ∈ Finset.univ.image e, q ^ k := by
    simp only [SignedChainData.dLL]
    push_cast
    rw [Finset.sum_image (fun x _ y _ h => hinj h), Finset.mul_sum]
    exact Finset.sum_le_sum (fun l _ => hterm l)
  set S := Finset.univ.image e
  set N := S.sup id + 1
  have hsub : S ⊆ Finset.Ico (D + L₂ + 1) N := by
    intro k hk
    rw [Finset.mem_Ico]
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hk
    refine ⟨hM l, ?_⟩
    have := Finset.le_sup (f := id) hk
    simp only [id] at this
    omega
  have hgeo : ∑ k ∈ S, q ^ k ≤ q ^ (D + L₂ + 1) / (1 - q) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => pow_nonneg hq0 _)).trans
      (geom_sum_Ico_le_of_lt_one hq0 hq1)
  have hz : (p : ℝ) ^ (-((D : ℕ) : ℤ) - L₁ - 1) = q ^ (D + L₁ + 1) := by
    rw [show (-((D : ℕ) : ℤ) - L₁ - 1) = -(((D + L₁ + 1 : ℕ)) : ℤ) by push_cast; ring]
    rw [zpow_neg, zpow_natCast, hq, inv_pow]
  rw [hz]
  have hqq : q ^ (D + L₂ + 1) ≤ q ^ (D + L₁ + 1) := pow_le_pow_of_le_one hq0 hq1.le (by omega)
  have h1q : 0 < 1 - q := by linarith
  have hfrac : q ^ (D + L₂ + 1) / (1 - q) ≤ 3 / 2 * q ^ (D + L₁ + 1) := by
    rw [div_le_iff₀ h1q]
    have hqn : 0 ≤ q ^ (D + L₁ + 1) := pow_nonneg hq0 _
    nlinarith
  calc (Dt.dLL j : ℝ) ≤ 2 * a * ∑ k ∈ S, q ^ k := hsum
    _ ≤ 2 * a * (3 / 2 * q ^ (D + L₁ + 1)) := by
        apply mul_le_mul_of_nonneg_left (hgeo.trans hfrac)
        linarith
    _ = 3 * a * q ^ (D + L₁ + 1) := by ring
end Formalism.MainNotions.Proposition5Numerics
