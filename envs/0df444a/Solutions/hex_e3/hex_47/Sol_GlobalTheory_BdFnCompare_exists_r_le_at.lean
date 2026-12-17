-- Prove2me | solution 1 for GlobalTheory.BdFnCompare.exists_r_le_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:32:09.547977+00:00
-- url     : https://prove2.me/submissions/7d0629ef-0a72-4413-a9b0-b80188c0e5c4

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeOfCompList
import Theorems.hex_cb.hex_d4.Thm_GlobalTheory_BdFnCompare_exists_sq_le
import Theorems.hex_58.hex_db.Thm_GlobalTheory_BdFnCompare_exists_le_of_compList
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_db.Thm_GlobalTheory_CxPts_compactSpace
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_9b.hex_2f.Thm_GlobalTheory_HodgeDomain_BdData_exp_le_r
import Theorems.hex_a9.hex_a0.Thm_GlobalTheory_IsArithVar_compactSpace
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_b5.hex_eb.Thm_GlobalTheory_Points_PtsOver_compactSpace
import Theorems.hex_d1.hex_77.Thm_GlobalTheory_ProjSpace_isProjOver_pullback_snd
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_ShFam_OddPrimesWithRootsOfUnity_nrm_pos
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam
open scoped Topology
open GlobalTheory GlobalTheory.BdFnCompare
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
namespace GlobalTheory.BdFnCompare
theorem _root_.solution (x x' : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ) :
    ∃ K : ℝ, ∀ y : CxPts (genStr s.T.Z) σ, ¬ LiesIn y (genBd s.T.Z) → x'.r σ y ≤ K * x.r σ y := by
  have : CompactSpace (CxPts (genStr s.T.Z) σ) :=
    CxPts.compactSpace σ (ProjSpace.isProjOver_pullback_snd _ s.T.Z.proj)
  choose ι hι using exists_le_of_compList x.cpt_list x'.cpt_list
  choose K hK1 hK using fun i => exists_sq_le (hι i) (x.nrm_div σ (ι i)) (x'.nrm_div σ i)
  refine ⟨1 + ∑ i, (1 + Real.log (K i)), fun y hy => ?_⟩
  have hr := x.exp_le_r σ y
  have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hP : 0 < ∏ i, x.nrm σ i y := Finset.prod_pos fun i _ => x.nrm_pos hy i
  have key : ∀ i, -Real.log (x'.nrm σ i y ^ 2) ≤ (1 + Real.log (K i)) * x.r σ y := fun i => by
    have h1 : ∏ i, x.nrm σ i y ≤ x.nrm σ (ι i) y := by
      classical
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (ι i))]
      exact mul_le_of_le_one_right ((x.nrm_div σ _).1 y).1
        (Finset.prod_le_one (fun i _ => ((x.nrm_div σ i).1 y).1) fun i _ => ((x.nrm_div σ i).1 y).2)
    have h2 : (∏ i, x.nrm σ i y) ^ 2 ≤ K i * x'.nrm σ i y ^ 2 := (pow_le_pow_left₀ hP.le h1 2).trans (hK i y)
    have h3 := Real.log_le_log (pow_pos hP 2) h2
    rw [Real.log_mul (by linarith [hK1 i]) (pow_pos (x'.nrm_pos hy i) 2).ne'] at h3
    have h4 : x.r σ y = Real.exp 1 - Real.log ((∏ i, x.nrm σ i y) ^ 2) := rfl
    have h5 : Real.log (K i) ≤ Real.log (K i) * x.r σ y :=
      le_mul_of_one_le_right (Real.log_nonneg (hK1 i)) (he.trans hr)
    linarith
  have e : x'.r σ y = Real.exp 1 + ∑ i, -Real.log (x'.nrm σ i y ^ 2) := by
    rw [OddPrimesWithRootsOfUnity.r, ← Finset.prod_pow, Real.log_prod (fun i _ => (pow_pos (x'.nrm_pos hy i) 2).ne'),
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [e, add_mul, one_mul, Finset.sum_mul]
  exact add_le_add hr (Finset.sum_le_sum fun i _ => key i)
end GlobalTheory.BdFnCompare
