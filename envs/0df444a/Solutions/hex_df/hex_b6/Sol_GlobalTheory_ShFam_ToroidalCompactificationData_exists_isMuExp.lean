-- Prove2me | solution 1 for GlobalTheory.ShFam.ToroidalCompactificationData.exists_isMuExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:26:07.678229+00:00
-- url     : https://prove2.me/submissions/84f66c93-6d69-49ad-b9ef-1d5337d24c38

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_81.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramBoundedByHodgeStatement
import Definitions.hex_d7.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjugatePointGramStatement
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Theorems.hex_14.hex_51.Thm_GlobalTheory_ShFam_MuExp_quad_nonneg
import Theorems.hex_8f.hex_db.Thm_GlobalTheory_ShFam_MuExp_exists_bd_all
import Theorems.hex_f7.hex_fa.Thm_GlobalTheory_ShFam_MuExp_mul_pow_le_rpow
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f4.hex_26.Thm_Formalism_MainNotions_ModuliIntegralCharts_Loc_gram_posDef
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_75.hex_8c.Thm_GlobalTheory_LieMet_IsBlockMetric_gram_posDef
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_22.hex_70.Thm_GlobalTheory_SelfCube_quad_nonneg
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_a3.hex_79.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_gram_posDef
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c5.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_DVR_QForm_gram_posDef
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ToroidalCompactificationData
open GlobalTheory.ShFam.MuExp
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.ShFam.ToroidalCompactificationData
theorem _root_.solution (x : ToroidalCompactificationData s) : ∃ C, x.IsMuExp C := by
  obtain ⟨C, k, hC, hb⟩ := exists_bd_all x
  refine ⟨(k : ℝ) + Real.log C, add_nonneg (Nat.cast_nonneg k) (Real.log_nonneg hC), fun σ y hy g τ v => ?_⟩
  obtain ⟨a, b⟩ := hb σ y hy g τ v
  have hr := x.exp_le_r σ y
  have hr0 : 0 < x.r σ y := (Real.exp_pos 1).trans_le hr
  have hm := mul_pow_le_rpow k hC hr
  have q0 := quad_nonneg (x.gram_posDef g τ) v
  have q1 := quad_nonneg ((x.hodge σ).pos y g τ) v
  have hp : 0 < x.r σ y ^ ((k : ℝ) + Real.log C) := Real.rpow_pos_of_pos hr0 _
  have e : x.r σ y ^ (-((k : ℝ) + Real.log C)) * x.r σ y ^ ((k : ℝ) + Real.log C) = 1 := by
    rw [← Real.rpow_add hr0, neg_add_cancel, Real.rpow_zero]
  have hn : 0 < x.r σ y ^ (-((k : ℝ) + Real.log C)) := Real.rpow_pos_of_pos hr0 _
  refine ⟨?_, b.trans (mul_le_mul_of_nonneg_right hm q0)⟩
  have a' := a.trans (mul_le_mul_of_nonneg_right hm q1)
  calc x.r σ y ^ (-((k : ℝ) + Real.log C)) * (star v ⬝ᵥ x.gram y g τ *ᵥ v).re
      ≤ x.r σ y ^ (-((k : ℝ) + Real.log C)) * (x.r σ y ^ ((k : ℝ) + Real.log C) *
        (star v ⬝ᵥ (x.hodge σ).gram y g τ *ᵥ v).re) := mul_le_mul_of_nonneg_left a' hn.le
    _ = (star v ⬝ᵥ (x.hodge σ).gram y g τ *ᵥ v).re := by rw [← mul_assoc, e, one_mul]
end GlobalTheory.ShFam.ToroidalCompactificationData
