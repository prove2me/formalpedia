-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.DBoundH.famPQ_holo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:45:57.221105+00:00
-- url     : https://prove2.me/submissions/bb2044f7-5423-4269-81e8-d3ad0ec4037e

import Definitions.hex_ce.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DetNeOfPosDef
import Definitions.hex_e9.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DBound
import Theorems.hex_74.hex_d0.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_const
import Theorems.hex_9f.hex_b7.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_add
import Theorems.hex_72.hex_08.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_mul
import Theorems.hex_84.hex_dd.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_det_diff
import Theorems.hex_05.hex_6f.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_inv
import Theorems.hex_13.hex_1b.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_trace_diff
import Theorems.hex_82.hex_76.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___e1b317e1e512
import Theorems.hex_9d.hex_85.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___b7015d52836f
import Theorems.hex_e0.hex_e2.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___9f01aa4891d4
import Theorems.hex_b0.hex_18.Thm_P2M_PositivityTheory_Rg_Sw_Glob_DBoundH_entD_toBlocks___94d427882cd3
import Theorems.hex_33.hex_31.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_bigM_diff
import Theorems.hex_6f.hex_f2.Thm_PositivityTheory_Rg_Sw_Glob_DBoundH_det_bigM_ne
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_6c.hex_10.Thm_GlobalTheory_LGrp_HasValueAt_zpow
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_eb.hex_ba.Thm_PositivityTheory_Rg_Sw_Glob_dSieg
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open PositivityTheory.Rg.Sw.Glob.DBoundH
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace PositivityTheory.Rg.Sw.Glob.DBoundH
theorem _root_.solution {m n : ℕ} (ε : Fin m → Bool) (t c : ℝ) (e : ℤ) (p q : ℕ) (X : Fin n → ℝ) (y : GR n)
    (u : Fin m → Fin n → ℂ) : DifferentiableOn ℂ (fun z => famPQ ε t c e p q y X z u) (stripS X) := by
  set S := stripS X
  have hM := bigM_diff y X S
  have hQ : ∀ s : ℂ, EntD S (fun z => (mR y * aC X z).toBlocks₂₁ * (s • 1) + (mR y * aC X z).toBlocks₂₂) :=
    fun s => entD_add (entD_mul (entD_toBlocks₂₁ hM) (entD_const _ _)) (entD_toBlocks₂₂ hM)
  have hP : ∀ s : ℂ, EntD S (fun z => (mR y * aC X z).toBlocks₁₁ * (s • 1) + (mR y * aC X z).toBlocks₁₂) :=
    fun s => entD_add (entD_mul (entD_toBlocks₁₁ hM) (entD_const _ _)) (entD_toBlocks₁₂ hM)
  have hd1 : ∀ z ∈ S, ((mR y * aC X z).toBlocks₂₁ * (Complex.I • 1) + (mR y * aC X z).toBlocks₂₂).det ≠ 0 :=
    fun z hz => (dSieg n y X z hz).2.2.1
  have hd2 : ∀ z ∈ S, ((mR y * aC X z).toBlocks₂₁ * ((-Complex.I) • 1) + (mR y * aC X z).toBlocks₂₂).det ≠ 0 :=
    fun z hz => (dSieg n y X z hz).2.2.2
  have hZ1 : EntD S (fun z => ptZ y X z Complex.I) := entD_mul (hP _) (entD_inv (hQ _) hd1)
  have hZ2 : EntD S (fun z => ptZ y X z (-Complex.I)) := entD_mul (hP _) (entD_inv (hQ _) hd2)
  have hj : DifferentiableOn ℂ (fun z => jC e p q y X z) S := by
    unfold jC
    refine (((det_diff hM).zpow (Or.inl fun z _ => det_bigM_ne y X z)).mul
      ((det_diff (hQ _)).zpow (Or.inl fun z hz => hd1 z hz))).mul ((det_diff (hQ _)).zpow (Or.inl fun z hz => hd2 z hz))
  have hg : DifferentiableOn ℂ (fun z => gC ε t c (ptZ y X z Complex.I) (ptZ y X z (-Complex.I)) u) S := by
    unfold gC
    refine DifferentiableOn.cexp ?_
    exact ((trace_diff (entD_mul hZ1 (entD_const _ _))).const_mul _).sub
      ((trace_diff (entD_mul hZ2 (entD_const _ _))).const_mul _)
  exact hj.mul hg
end PositivityTheory.Rg.Sw.Glob.DBoundH
