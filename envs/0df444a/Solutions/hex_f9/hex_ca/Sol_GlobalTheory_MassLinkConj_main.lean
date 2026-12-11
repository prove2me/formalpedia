-- Prove2me | solution 1 for GlobalTheory.MassLinkConj.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:17.631526+00:00
-- url     : https://prove2.me/submissions/ca31aef3-ca81-43a1-991c-b1a4e0a50136

import Mathlib
import Definitions.hex_8a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestFurther
import Definitions.hex_19.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryLiftInThetaGroup
import Definitions.hex_78.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryPartIsInvertibleUnitaryAdelic
import Definitions.hex_d4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralAtOfAdelicIntegralAt
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_e1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameStabiliserMapsToCompletedLatticeStatement
import Definitions.hex_93.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryKottwitzEquivalenceStatement
import Definitions.hex_e0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialUnitaryRepresentativesThetaCompatible
import Theorems.hex_38.hex_02.Thm_GlobalTheory_MassLinkConj_mulVec_mem_hat
import Theorems.hex_b6.hex_e9.Thm_GlobalTheory_MassLinkConj_sEquiv_cast
import Theorems.hex_06.hex_3a.Thm_GlobalTheory_MassLinkConj_finHom_rat
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_MassLinkConj_det_mem_intAf
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_14.Thm_Formalism_L2_Ker_IntOff_hat
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_aa.hex_03.Thm_GlobalTheory_AdLat_Translate_mulVec_mem_hat
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_36.hex_3d.Thm_GlobalTheory_FinUA_isUA_finHom
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_62.hex_06.Thm_GlobalTheory_MassLift_lift_spec
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_16.hex_18.Thm_GlobalTheory_RatInt_mem_range_of_iA_mem
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_d7.hex_4b.Thm_GlobalTheory_Toroidal_TorModel_lift_spec
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_57.hex_41.Thm_GlobalTheory_TwU_KapLawLt_congr
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.FWT GlobalTheory.CovTop
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.MassLinkConj
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 2000000
namespace GlobalTheory.MassLinkConj
theorem _root_.solution : ∀ (D : D7) (Tu : Type) (Cl : LevCh D Tu) (t0 : Tu), Cl.Is t0 → ∀ (i : Fin D.R.m), letI : IsCMField D.host.E := D.host.isCMField_hostE; ∀ (J : Type) (s : J → Matrix (Fin D.R.r) (Fin D.R.r) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E)), GlobalTheory.SUVol.IsSReps (GlobalTheory.MassLink.gm D i) (GlobalTheory.MassLink.lat Cl i : Set (Fin D.R.r → D.host.E)) 1 s → ∀ (j j' : J) (g : Theta.GA D (Wc D i)) (γ : GL (Fin (Wc D i).rank) D.host.E), g ∈ Theta.GQ (Wc D i) → Theta.matHom (Wc D i) g = Formalism.UG.bc (GlobalTheoryTheory.GenusMassVolumes.inclR (GlobalTheoryTheory.GenusMassVolumes.AF D.host.F)) γ → Formalism.IndefR.Lev.finE (Wc D i) ((GlobalTheory.MassLink.lift D i (s j'))⁻¹ * g * GlobalTheory.MassLink.lift D i (s j)) ∈ GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.levW Cl i (LevelP.full Cl.Pg D.R.r ℂ) → IsIntegral ℤ (γ : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E).det ∧ ((γ : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) D.host.E).det = 1 → j = j') := by
  intro D Tu Cl t0 hCl i
  letI : IsCMField D.host.E := D.host.isCMField_hostE
  intro J s hS j j' g γ _ hgm hk
  obtain ⟨-, hl⟩ := GlobalTheory.MassLift.lift_spec D i (s j) (hS.1 j)
  obtain ⟨-, hl'⟩ := GlobalTheory.MassLift.lift_spec D i (s j') (hS.1 j')
  have hfg := finHom_rat D (Wc D i) g γ hgm
  set k := Theta.finHom (Wc D i) ((GlobalTheory.MassLink.lift D i (s j'))⁻¹ * g * GlobalTheory.MassLink.lift D i (s j)) with hkdef
  have hkeq : (Theta.finHom (Wc D i) (GlobalTheory.MassLink.lift D i (s j'))).1 * k.1 =
      (Theta.finHom (Wc D i) g).1 * (Theta.finHom (Wc D i) (GlobalTheory.MassLink.lift D i (s j))).1 := by
    rw [← Units.val_mul, ← Units.val_mul, hkdef, ← map_mul, ← map_mul]
    congr 2
    group
  rw [hl, hl', hfg] at hkeq
  have hSt : Formalism.UG.bc (Formalism.IndefR.Lev.swapAE D) k ∈ Formalism.L2.DIV.St (Cl.βW i) := Formalism.L2.DIV.parLev_St hk.1
  have hfr : Formalism.L2.DIV.IsFrame (Cl.βW i) (Cl.ΛW i) := by obtain ⟨c, h, -⟩ := hCl.βW i; exact h
  have hdet1 : ∀ t : Matrix (Fin D.R.r) (Fin D.R.r) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E),
      GlobalTheory.SUVol.IsSA (GlobalTheory.MassLink.gm D i) t → (t.submatrix (Fin.cast (rank_Wc i)) (Fin.cast (rank_Wc i))).det = 1 := by
    intro t ht
    exact (Matrix.det_submatrix_equiv_self (finCongr (rank_Wc i)) t).trans ht.2
  have hdk : k.1.det = (1 : Af D.host.F) ⊗ₜ[D.host.F] γ.1.det := by
    have := congrArg Matrix.det hkeq
    rw [Matrix.det_mul, Matrix.det_mul, hdet1 _ (hS.1 j), hdet1 _ (hS.1 j'), one_mul, mul_one] at this
    rw [this]
    exact (RingHom.map_det (Algebra.TensorProduct.includeRight :
      D.host.E →ₐ[D.host.F] Af D.host.F ⊗[D.host.F] D.host.E).toRingHom _).symm
  refine ⟨?_, fun hγ => ?_⟩
  · have hm := det_mem_intAf _ _ hSt
    have e : (Formalism.UG.bc (Formalism.IndefR.Lev.swapAE D) k).1.det = Formalism.L2.Col.iA D.host.F D.host.E
        γ.1.det := by
      show ((Formalism.IndefR.Lev.swapAE D).mapMatrix k.1).det = _
      rw [← RingHom.map_det, hdk]
      rfl
    rw [e] at hm
    obtain ⟨c, hc⟩ := GlobalTheory.RatInt.mem_range_of_iA_mem _ hm
    rw [← hc]
    exact RingOfIntegers.isIntegral_coe c
  · have hU : GlobalTheory.UCls.IsUA (IsCMField.complexConj D.host.E) (-((Wc D i).gram)ᵀ)
        (k.1 : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E)) :=
      GlobalTheory.FinUA.isUA_finHom D (Wc D i) _
    have h1 : ∀ x ∈ GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (Cl.ΛW i : Set (Fin (Wc D i).rank → D.host.E)),
        (k.1 : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E)) *ᵥ x ∈
          GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (Cl.ΛW i : Set (Fin (Wc D i).rank → D.host.E)) :=
      fun x hx => mulVec_mem_hat D (Cl.βW i) (Cl.ΛW i) hfr k hSt x hx
    have hSt' : Formalism.UG.bc (Formalism.IndefR.Lev.swapAE D) k⁻¹ ∈ Formalism.L2.DIV.St (Cl.βW i) := by
      rw [map_inv]; exact inv_mem hSt
    have h2 : ∀ x ∈ GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (Cl.ΛW i : Set (Fin (Wc D i).rank → D.host.E)),
        ∃ y ∈ GlobalTheory.AdLat.hat (maximalRealSubfield D.host.E) (Cl.ΛW i : Set (Fin (Wc D i).rank → D.host.E)),
          (k.1 : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E)) *ᵥ y = x := by
      intro x hx
      refine ⟨(k⁻¹).1 *ᵥ x, mulVec_mem_hat D (Cl.βW i) (Cl.ΛW i) hfr k⁻¹ hSt' x hx, ?_⟩
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    have he : (s j').submatrix (Fin.cast (rank_Wc i)) (Fin.cast (rank_Wc i)) *
        (k.1 : Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) (GlobalTheory.AdLat.RA (maximalRealSubfield D.host.E) D.host.E)) =
        GlobalTheory.UCls.ratM (maximalRealSubfield D.host.E) γ.1 * (s j).submatrix (Fin.cast (rank_Wc i)) (Fin.cast (rank_Wc i)) :=
      hkeq
    have hE := sEquiv_cast (rank_Wc i) (Wc D i).gram (Cl.ΛW i) (s j) (s j') k.1 γ.1 (hS.1 j) (hS.1 j') hU h1 h2 he hγ
    exact (hS.2.1 j' j hE).symm
end GlobalTheory.MassLinkConj
