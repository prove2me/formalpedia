-- Prove2me | solution 1 for GlobalTheory.CloseReg.closeSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:19:36.91919+00:00
-- url     : https://prove2.me/submissions/a9e08fa7-09e6-4de1-8d91-ff2042d83f72

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_d5.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogPowerSqrtLeCubeRootStatement
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KaehlerBallIntegralBoundStatement
import Definitions.hex_0a.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartCompactCoverBoundsStatement
import Definitions.hex_df.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosenessStatement
import Theorems.hex_49.hex_4b.Thm_GlobalTheory_CloseReg_asymp
import Theorems.hex_c0.hex_96.Thm_GlobalTheory_CloseReg_exists_pos_le
import Theorems.hex_56.hex_7a.Thm_GlobalTheory_CloseReg_local_close
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_46.hex_f4.Thm_GlobalTheory_CoverCharts_exists_pos_le
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4c.hex_31.Thm_GlobalTheory_Mean4O_Setup_Core_exp_le_r
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_7a.hex_53.Thm_GlobalTheory_ThetaSpan_exists_pos_le
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ChernReg GlobalTheory.CxPts GlobalTheory.TrueGeo
open GlobalTheory GlobalTheory.CloseReg
namespace GlobalTheory.CloseReg
theorem _root_.solution : Hypotheses2 → HypothesesH → KernelSt → GradSt → CloseSt := by
  intro _ _ hK hG D O x P h hf hR
  obtain ⟨Cg, μ, hCg, hμ, hgr⟩ := hG D O x P h hf hR
  choose A B t₁ hA hB ht₁ hclose using fun c σ => local_close hK O x P h Cg μ hCg hμ hgr c σ
  haveI : Fintype O.s.Comp := Fintype.ofFinite _
  haveI : Fintype (D.what₂.LL →+* ℂ) := Fintype.ofFinite _
  have hle_sum : ∀ (F : O.s.Comp → (D.what₂.LL →+* ℂ) → ℝ), (∀ c σ, 0 ≤ F c σ) → ∀ c σ, F c σ ≤ ∑ c, ∑ σ, F c σ :=
    fun F hF c σ => (Finset.single_le_sum (f := fun σ => F c σ) (fun σ _ => hF c σ) (Finset.mem_univ σ)).trans
      (Finset.single_le_sum (f := fun c => ∑ σ, F c σ) (fun c _ => Finset.sum_nonneg fun σ _ => hF c σ)
        (Finset.mem_univ c))
  obtain ⟨As, hAs⟩ : ∃ a : ℝ, a = ∑ c, ∑ σ, A c σ := ⟨_, rfl⟩
  obtain ⟨Bs, hBs⟩ : ∃ b : ℝ, b = ∑ c, ∑ σ, B c σ := ⟨_, rfl⟩
  have hAs0 : 0 ≤ As := hAs ▸ Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun σ _ => hA c σ
  have hBs0 : 0 ≤ Bs := hBs ▸ Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun σ _ => hB c σ
  obtain ⟨t₂, ht₂, hle⟩ := exists_pos_le (fun q : O.s.Comp × (D.what₂.LL →+* ℂ) => t₁ q.1 q.2) fun q => ht₁ _ _
  obtain ⟨t₃, ht₃, hasy⟩ := asymp As Bs μ |P.K| hAs0 hBs0 hμ (abs_nonneg _)
  refine ⟨min t₂ t₃, lt_min ht₂ ht₃, fun t ht htt c σ τ i hi y hy hry => ?_⟩
  have e : P.regFund c σ τ i t y = rho (P.om c σ) (P.exph c σ) (psi O x c σ τ i) y t + P.K * t ^ 2 := if_pos hi
  rw [e]
  have h1 := hclose c σ t ht (htt.trans ((min_le_left _ _).trans (hle (c, σ)))) τ i y hy hry
  have hcore : O.Core := ⟨x, P, h⟩
  have hℓ0 : 0 ≤ Real.log (1 / t) := le_trans (by positivity) ((hcore.exp_le_r c σ y).trans hry)
  have hb : B c σ ≤ Bs := hBs ▸ hle_sum B hB c σ
  have ha : A c σ ≤ As := hAs ▸ hle_sum A hA c σ
  have hp : (Real.log (1 / t) + B c σ) ^ μ ≤ (Real.log (1 / t) + Bs) ^ μ :=
    Real.rpow_le_rpow (by linarith [hB c σ]) (by linarith) hμ
  have hp0 : 0 ≤ (Real.log (1 / t) + B c σ) ^ μ := Real.rpow_nonneg (by linarith [hB c σ]) _
  have hs0 : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht.le _
  have h2 : A c σ * (Real.log (1 / t) + B c σ) ^ μ * t ^ ((1 : ℝ) / 2) ≤
      As * (Real.log (1 / t) + Bs) ^ μ * t ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul ha hp hp0 hAs0) hs0
  have h3 : P.K * t ^ 2 ≤ |P.K| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have h4 := hasy t ht (htt.trans (min_le_right _ _))
  linarith
end GlobalTheory.CloseReg
