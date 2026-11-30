-- Prove2me | solution 1 for QEC.Coding.BDL26RandomPerturbation.planeUExpr_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T10:20:56.101313+00:00
-- url     : https://prove2.me/submissions/71f15344-75b3-4396-a567-7ae7e17e53f6

import Definitions.hex_1b.hex_c6.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_TriangleDecision
import Definitions.hex_e6.hex_88.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ExactRealProgram
import Theorems.hex_8c.hex_9e.Thm_QEC_Coding_BDL26RandomPerturbation_dotExpr_eval
import Theorems.hex_b3.hex_d1.Thm_QEC_Coding_BDL26RandomPerturbation_vertexExpr_eval
import Theorems.hex_0d.hex_85.Thm_QEC_Coding_BDL26RandomPerturbation_centerExpr_eval
import Theorems.hex_fe.hex_b9.Thm_QEC_Coding_BDL26RandomPerturbation_subExpr_eval
import Theorems.hex_b0.hex_e4.Thm_QEC_Coding_BDL26RandomPerturbation_determinantExpr_eval
import Theorems.hex_c6.hex_e6.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_fst
import Theorems.hex_06.hex_0b.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_axialEquiv_snd_apply
import Theorems.hex_0f.hex_f1.Thm_QEC_Coding_ProbabilisticConstruction_SphericalCap_barycenterMap_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_fst
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.axialEquiv_snd_apply
attribute [local simp] QEC.Coding.ProbabilisticConstruction.SphericalCap.barycenterMap_apply


attribute [local simp] QEC.Coding.BDL26RandomPerturbation.vertexExpr_eval
attribute [local simp] QEC.Coding.BDL26RandomPerturbation.centerExpr_eval

set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open scoped InnerProductSpace BigOperators
namespace QEC.Coding.BDL26RandomPerturbation
theorem _root_.solution (a : Fin 3 → Space) (z : Space) (ρ : ℝ) :
    planeUExpr.eval a z ρ = planeU (a 1-a 0) (a 2-a 0) (z-a 0) := by
  have hb := subExpr_eval (vertexExpr 1) (vertexExpr 0) a z ρ (a 1) (a 0)
    (fun _ => rfl) (fun _ => rfl)
  have hc := subExpr_eval (vertexExpr 2) (vertexExpr 0) a z ρ (a 2) (a 0)
    (fun _ => rfl) (fun _ => rfl)
  have hd := subExpr_eval centerExpr (vertexExpr 0) a z ρ z (a 0)
    (fun _ => rfl) (fun _ => rfl)
  have hcc := dotExpr_eval _ _ a z ρ _ _ hc hc
  have hdb := dotExpr_eval _ _ a z ρ _ _ hd hb
  have hdc := dotExpr_eval _ _ a z ρ _ _ hd hc
  have hbc := dotExpr_eval _ _ a z ρ _ _ hb hc
  simp only [planeUExpr,RealExpr.eval,hcc,hdb,hdc,hbc,determinantExpr_eval,
    real_inner_self_eq_norm_sq,planeU]
end QEC.Coding.BDL26RandomPerturbation
