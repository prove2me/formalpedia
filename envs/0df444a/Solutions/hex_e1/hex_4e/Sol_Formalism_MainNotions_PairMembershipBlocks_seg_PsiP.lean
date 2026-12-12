-- Prove2me | solution 1 for Formalism.MainNotions.PairMembershipBlocks.seg_PsiP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T10:05:55.965793+00:00
-- url     : https://prove2.me/submissions/fb4d23b2-82ee-496f-bce8-3922b83a3b60

import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Definitions.hex_1b.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_PlMonPsiExpPAdd
import Definitions.hex_8a.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_SlackBoundJoint
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Definitions.hex_33.hex_7c.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_ProdRangeZmod
import Theorems.hex_33.hex_e9.Thm_Formalism_MainNotions_PairMembershipBlocks_restSpec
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_dc.hex_c0.Thm_Formalism_MainNotions_NormalSetCounting_restSpec
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_12.hex_49.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_add
import Theorems.hex_0f.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mul
import Theorems.hex_87.hex_d1.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_le
import Theorems.hex_ef.hex_e6.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_posOf_add_n
import Theorems.hex_b2.hex_4c.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_shift
import Theorems.hex_17.hex_5c.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_add
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_fd.hex_e3.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_mul
import Theorems.hex_d1.hex_59.Thm_Formalism_MainNotions_Proposition5Numerics_fr_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.NormalSetCounting
  Formalism.MainNotions.TraceSpectra
namespace Formalism.MainNotions.PairMembershipBlocks
theorem _root_.solution (p : ℕ) {n' r K m : ℕ} [NeZero n'] [NeZero r] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (hk : m + 1 = r + K) (Fr : Frames n' r) (L₁ N₁ : ℕ) (hV : Fr.Valid L₁ N₁) {J : ℕ}
    [NeZero J] (Dt : SignedChainData p O r J) (hJ : J = Fr.J) (hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card)
    (hgP : ∀ j (mm : Fin r), Dt.gP j mm = (Fr.fr (segZ j + 1) (r - 1) - Fr.fr (segZ j) (r - 1)).toNat)
    (j : ZMod J) (A : MvPolynomial (ℤ × Fin r) O) (hA : A ∈ supported O {v : ℤ × Fin r | v.1 ∈ Fr.letters (segZ j)}) :
    MvPolynomial.map (algebraMap O (KK O)) (rename (castV hk) (phSeg O K p Fr (segZ j) (plEmb O r K A))) =
      PsiP (O := O) Fr p hk Dt.nL (Dt.ph (chi Fr Dt.nL (KK O) j (MvPolynomial.map (algebraMap O (KK O)) A))) := by
  have hsp := Formalism.MainNotions.NormalSetCounting.restSpec n' r Fr L₁ N₁ hV J Dt.nL hnL j
  obtain ⟨-, hper, hmono, hgap, -⟩ := hV
  have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr (NeZero.ne r)
  rw [MvPolynomial.supported_eq_adjoin_X] at hA
  induction hA using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨y, a⟩, hy, rfl⟩ := hx
    have hy' : y ∈ Fr.letters (segZ j) := hy
    simp only [plEmb, phSeg, chi, rename_X, aeval_X, map_pow, map_X, if_pos hy']
    rcases hsp y hy' with ⟨l, rfl, hml⟩ | ⟨mm, rfl, hml⟩ | ⟨mm, rfl, hml⟩
    · rw [hml]
      simp only [SignedChainData.ph, PsiP, aeval_X]
      rfl
    · rw [hml]
      simp only [SignedChainData.ph, PsiP, aeval_X]
      rfl
    · rw [hml]
      simp only [SignedChainData.ph, PsiP, aeval_X, map_pow, ← pow_mul, SignedChainData.P]
      obtain ⟨s, hs, hsh⟩ := Formalism.MainNotions.Proposition5Numerics.DdG.shift Fr hper hJ (j - 1)
      simp only [sub_add_cancel] at hsh
      have hA1 : ∀ k, Fr.fr (segZ (j - 1)) k = Fr.fr (segZ j - 1) k + s := fun k => (hsh k).1
      have hA2 : ∀ k, Fr.fr (segZ (j - 1) + 1) k = Fr.fr (segZ j) k + s := fun k => (hsh k).2
      have e1 : plVar Fr hk Dt.nL (⟨j - 1, Sum.inr mm⟩ : TL J Dt.nL r) a =
          castV hk (posOf n' (Fr.fr (segZ j - 1) (r - 1 - mm.val)), Fin.castAdd K a) := by
        show (posOf n' (Fr.fr (segZ (j - 1)) (r - 1 - mm.val)), Fin.cast hk.symm (Fin.castAdd K a)) = _
        rw [hA1]
        rcases hs with rfl | rfl
        · rw [add_zero]
          rfl
        · rw [Formalism.MainNotions.Proposition5Numerics.DdG.posOf_add_n]
          rfl
      have e2 : lowP Fr p (⟨j - 1, Sum.inr mm⟩ : TL J Dt.nL r) * p ^ Dt.gP (j - 1) mm =
          p ^ Fr.dist (segZ j) (Fr.fr (segZ j - 1) (r - 1 - mm.val)) := by
        show p ^ Fr.dist (segZ (j - 1)) (Fr.fr (segZ (j - 1)) (r - 1 - mm.val)) * p ^ Dt.gP (j - 1) mm = _
        rw [← pow_add, hgP]
        congr 1
        simp only [Frames.dist, hA1, hA2]
        have h1 := Formalism.MainNotions.Proposition5Numerics.DdG.fr_le Fr hmono (segZ j - 1) (Nat.sub_le (r - 1) mm.val) (by omega)
        have h2 := hgap (segZ j - 1)
        simp only [sub_add_cancel] at h2
        have h3 := Formalism.MainNotions.Proposition5Numerics.DdG.fr_le Fr hmono (segZ j) (Nat.zero_le (r - 1)) (by omega)
        omega
      rw [e1, e2]
  | algebraMap c =>
    simp only [MvPolynomial.algebraMap_eq, MvPolynomial.algHom_C, map_C]
  | add x y _ _ hx hy =>
    simp only [map_add]
    rw [hx, hy]
  | mul x y _ _ hx hy =>
    simp only [map_mul]
    rw [hx, hy]
end Formalism.MainNotions.PairMembershipBlocks
