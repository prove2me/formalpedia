-- Prove2me | solution 1 for GlobalTheory.ChernReg.contDiffOn_jet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:08:31.279493+00:00
-- url     : https://prove2.me/submissions/9ebbfa78-f87f-400c-a17b-0af20f37ae25

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolSprayApply
import Definitions.hex_8f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetSmoothOfInvertibleMetric
import Theorems.hex_4e.hex_32.Thm_GlobalTheory_ChernReg_contDiffOn_del_apply
import Theorems.hex_a8.hex_8a.Thm_GlobalTheory_ChernReg_contDiffOn_chris
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_03.hex_66.Thm_GlobalTheory_ChernReg_jet_succ
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero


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
open Filter Topology Matrix
open scoped ContDiff
open ReciprocityTheory.L2DbarEstimates
open GlobalTheory GlobalTheory.ChernReg
variable {d : ℕ} {U : Set (V d)} {b : V d → Matrix (Fin d) (Fin d) ℂ}
namespace GlobalTheory.ChernReg
theorem _root_.solution (d : ℕ) (U : Set (ReciprocityTheory.L2DbarEstimates.V d)) (b : ReciprocityTheory.L2DbarEstimates.V d → Matrix (Fin d) (Fin d) ℂ)
    (hU : IsOpen U) (hb : ∀ k l, ContDiffOn ℝ ∞ (fun v => b v k l) U) (hu : ∀ v ∈ U, IsUnit (b v).det) (n : ℕ) :
    ContDiffOn ℝ ∞ (GlobalTheory.ChernReg.jet b n) (U ×ˢ (Set.univ : Set (ReciprocityTheory.L2DbarEstimates.V d))) := by
  induction n with
  | zero => exact contDiffOn_fst
  | succ n ih =>
    rw [show jet b (n + 1) = fun q => GlobalTheory.del (jet b n) (id q) (q.2, -christoffel b q.1 q.2) from funext (jet_succ b n)]
    exact contDiffOn_del_apply (hU.prod isOpen_univ) ih contDiffOn_id
      (contDiffOn_snd.prodMk (contDiffOn_chris hU hb hu).neg) (Set.mapsTo_id _)
end GlobalTheory.ChernReg
