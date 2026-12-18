-- Prove2me | solution 1 for UpperTheory.Gal.FiniteEtaleModels.betaH_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:07:46.439831+00:00
-- url     : https://prove2.me/submissions/149e9845-382a-4d4c-9aa8-0ac87ca54774

import Mathlib
import Definitions.hex_6f.hex_b5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_GalOfKer
import Definitions.hex_94.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntIntCast
import Definitions.hex_ac.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ABetaH
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_2e.hex_29.Thm_GlobalTheory_AdelicSim_inAf_mem
import Theorems.hex_ed.hex_79.Thm_GlobalTheory_AdelicSim_inAf_nsmul
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_8b.hex_d4.Thm_GlobalTheory_DualCon_Fam_ev
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_7b.hex_46.Thm_GlobalTheory_HeckeApprox_inAf_mem
import Theorems.hex_e2.hex_c1.Thm_GlobalTheory_HeckeApprox_inAf_nsmul
import Theorems.hex_2e.hex_6a.Thm_GlobalTheory_HeckeApprox_inAf_sub
import Theorems.hex_89.hex_65.Thm_GlobalTheory_HkClopen_Loc_congr
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_22.hex_81.Thm_GlobalTheory_LKGeo_DenEnd_inAf_mem
import Theorems.hex_44.hex_16.Thm_GlobalTheory_LKGeo_LatDiv_eq_nsmul_of_inAf_eq_nsmul
import Theorems.hex_e2.hex_2b.Thm_GlobalTheory_LKGeo_ModLim_inAf_mem
import Theorems.hex_b3.hex_1b.Thm_GlobalTheory_LKGeo_actAf_inAf
import Theorems.hex_d5.hex_be.Thm_GlobalTheory_LKGeo_actAf_mem_laHat
import Theorems.hex_8d.hex_81.Thm_GlobalTheory_LKGeo_actG_actAf
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_LKGeo_exists_inAf_add_nsmul_of_mem_laHat
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_0c.Thm_GlobalTheory_LogDR_Chart_HasImage_sub_mem
import Theorems.hex_10.hex_f0.Thm_GlobalTheory_PDiv_CocycleSum_mul_apply
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_c2.hex_25.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_mul
import Theorems.hex_b0.hex_a9.Thm_GlobalTheory_ShFam_Pad_HTBound_Rep_map_one
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_5d.hex_b5.Thm_GlobalTheory_T_lattice_endomorphism_integral_approximation
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_b7.hex_f7.Thm_GlobalTheory_UPel_HT_EtLev_IsEtLev_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open GlobalTheory.HeckeApprox (inAf_sub inAf_nsmul inAf_mem inAfH)
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.FiniteEtaleModels
namespace UpperTheory.Gal.FiniteEtaleModels
theorem _root_.solution : BetaH := by
  intro p _ D G L h κ n hn hnp hnκ hI hκ
  set u := L.actG h with hu
  set ui := L.actG h⁻¹ with hui
  have hinv : ∀ v, ui (u v) = v := by
    intro v
    rw [hu, hui, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hinv' : ∀ v, u (ui v) = v := by
    intro v
    rw [hu, hui, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hIu : ∀ v ∈ LaHat D, u v ∈ LaHat D := hI
  set h₀ : Module.End (AfP p) (AfP p ⊗[ℚ] VQ D) := κ • ui with hh₀
  have h₀app : ∀ v, h₀ v = κ • ui v := fun v => rfl
  have h₀mem : ∀ v ∈ LaHat D, h₀ v ∈ LaHat D := by
    intro v hv
    obtain ⟨v', hv', e⟩ := hκ v hv
    rw [h₀app, ← map_nsmul, ← e, hinv]
    exact hv'
  have h₀u : ∀ v, u (h₀ v) = κ • v := by
    intro v
    rw [h₀app, map_nsmul, hinv']
  have h₀c : ∀ (c : D.O) v, h₀ (actAf D c v) = actAf D c (h₀ v) := by
    intro c v
    rw [h₀app, h₀app, hui, actG_actAf, map_nsmul]
  obtain ⟨φ, hφ⟩ := GlobalTheory.T.lattice_endomorphism_integral_approximation p D h₀ h₀mem
  obtain ⟨k, m, hkm⟩ : ∃ k : ℕ, ∃ m : ℤ, (κ : ℤ) * k = 1 + n * m := by
    have hc : Nat.Coprime κ n := hnκ.symm
    have e := Nat.gcd_eq_gcd_ab κ n
    rw [hc.gcd_eq_one] at e
    have hn' : (0:ℤ) < n := by exact_mod_cast hn
    refine ⟨(Nat.gcdA κ n % n).toNat, -(Nat.gcdB κ n) - κ * (Nat.gcdA κ n / n), ?_⟩
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn'.ne'), Int.emod_def]
    push_cast at e
    linear_combination -e
  have hsm : ∀ {M : Type} [AddCommGroup M] (y : M), (κ * k) • y = y + n • (m • y) := by
    intro M _ y
    have : (((κ * k : ℕ) : ℤ)) • y = ((1:ℤ) + n * m) • y := by push_cast; rw [hkm]
    rw [natCast_zsmul] at this
    rw [this, add_smul, one_smul, mul_smul, natCast_zsmul]
  have key : ∀ x, ∃ v ∈ LaHat D, u (inAf D (k • φ n x)) = inAf D x + n • v := by
    intro x
    obtain ⟨w, hw, e⟩ := hφ n hn hnp x
    refine ⟨m • inAf D x - k • u w, ?_, ?_⟩
    · exact sub_mem (zsmul_mem (inAf_mem D x) _) (nsmul_mem (hIu w hw) _)
    · have e2 : inAf D (φ n x) = h₀ (inAf D x) - n • w := by rw [e]; abel
      rw [inAf_nsmul, e2, map_nsmul, map_sub, h₀u, map_nsmul, smul_sub, smul_smul, mul_comm k κ, hsm,
        smul_sub n, smul_comm n k (u w)]
      abel
  have hg : ∀ x, (k • φ n) x = k • φ n x := fun x => rfl
  refine ⟨k • φ n, ?_, ?_, ?_, ?_⟩
  · intro c x
    rw [hg, hg]
    obtain ⟨w1, hw1, e1⟩ := hφ n hn hnp (c • x)
    obtain ⟨w2, hw2, e2⟩ := hφ n hn hnp x
    have a1 : inAf D (φ n (c • x)) = h₀ (inAf D (c • x)) - n • w1 := by rw [e1]; abel
    have a2 : inAf D (φ n x) = h₀ (inAf D x) - n • w2 := by rw [e2]; abel
    have hE : inAf D (k • φ n (c • x) - c • (k • φ n x)) = n • (k • (actAf D c w2 - w1)) := by
      rw [inAf_sub, inAf_nsmul, ← actAf_inAf, inAf_nsmul, map_nsmul, a1, a2, ← actAf_inAf, h₀c, map_sub,
        map_nsmul, smul_sub, smul_sub, smul_sub, smul_sub, smul_comm k n w1, smul_comm k n (actAf D c w2)]
      abel
    obtain ⟨z, hz⟩ := LatDiv.eq_nsmul_of_inAf_eq_nsmul p D _ n hn hnp _
      (nsmul_mem (sub_mem (actAf_mem_laHat D c hw2) hw1) k) hE
    exact ⟨z, by rw [← hz]; abel⟩
  · intro x z hxz
    rw [hg] at hxz
    obtain ⟨v, hv, e⟩ := key x
    rw [hxz, inAf_nsmul, map_nsmul] at e
    have hx : inAf D x = n • (u (inAf D z) - v) := by rw [smul_sub, e]; abel
    exact LatDiv.eq_nsmul_of_inAf_eq_nsmul p D x n hn hnp _ (sub_mem (hIu _ (inAf_mem D z)) hv) hx
  · intro x
    obtain ⟨y, w, hw, e⟩ := exists_inAf_add_nsmul_of_mem_laHat p D n hn hnp (u (inAf D x)) (hIu _ (inAf_mem D x))
    obtain ⟨v, hv, ev⟩ := key y
    have hd : inAf D (k • φ n y) - inAf D x = ui (n • (v - w)) := by
      rw [← hinv (inAf D (k • φ n y) - inAf D x), map_sub, ev, e]
      congr 1
      rw [smul_sub]
      abel
    have h1 : inAf D (κ • (k • φ n y - x)) = n • h₀ (v - w) := by
      rw [inAf_nsmul, inAf_sub, hd, map_nsmul, h₀app, smul_comm κ n]
    obtain ⟨z1, hz1⟩ := LatDiv.eq_nsmul_of_inAf_eq_nsmul p D _ n hn hnp _ (h₀mem _ (sub_mem hv hw)) h1
    refine ⟨y, k • z1 - m • (k • φ n y - x), ?_⟩
    have ht := hsm (k • φ n y - x)
    rw [mul_comm κ k, ← smul_smul, hz1] at ht
    rw [hg, smul_sub, smul_comm n k z1, ht]
    abel
  · intro x
    rw [hg]
    exact key x
end UpperTheory.Gal.FiniteEtaleModels
