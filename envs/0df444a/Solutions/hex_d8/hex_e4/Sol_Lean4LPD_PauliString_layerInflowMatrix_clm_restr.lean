-- Prove2me | solution 1 for Lean4LPD.PauliString.layerInflowMatrix_clm_restr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T07:48:19.054342+00:00
-- url     : https://prove2.me/submissions/99f2a037-fb36-4c9f-b7a4-a37dc1a2f751

module
public import Definitions.hex_3b.hex_e2.Def_LeanPool_LowWeightPauliDynamics_Pauli_Flow
public import Definitions.hex_f0.hex_10.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerWitness
public import Definitions.hex_8d.hex_81.Def_LeanPool_LowWeightPauliDynamics_Schur
public import Definitions.hex_30.hex_e1.Def_LeanPool_LowWeightPauliDynamics_Pauli_LayerFlow
public import Theorems.hex_dd.hex_20.Thm_Lean4LPD_PauliString_stayAct_apply
public import Theorems.hex_b8.hex_6a.Thm_Lean4LPD_PauliString_jumpAct_apply
public import Theorems.hex_0a.hex_72.Thm_Lean4LPD_PauliString_stayAct_zero
public import Theorems.hex_95.hex_7f.Thm_Lean4LPD_PauliString_jumpAct_zero
public import Theorems.hex_ab.hex_fb.Thm_Lean4LPD_PauliString_layerJump_single_eq_zero_of_weight_lt
public import Theorems.hex_14.hex_e6.Thm_Lean4LPD_PauliString_mem_antiLayer
public import Theorems.hex_89.hex_47.Thm_Lean4LPD_PauliString_cls_fst
public import Theorems.hex_6b.hex_cd.Thm_Lean4LPD_PauliString_cls_herm
public import Theorems.hex_de.hex_c4.Thm_Lean4LPD_PauliString_cls_snd
public import Theorems.hex_75.hex_50.Thm_Lean4LPD_PauliString_coeffVec_apply
public import Theorems.hex_0f.hex_3d.Thm_Lean4LPD_PauliString_cover_nil
public import Theorems.hex_40.hex_ed.Thm_Lean4LPD_PauliString_herm_x
public import Theorems.hex_11.hex_9d.Thm_Lean4LPD_PauliString_herm_z
public import Theorems.hex_78.hex_ad.Thm_Lean4LPD_PauliString_mem_antiSites
public import Theorems.hex_0d.hex_d9.Thm_Lean4LPD_PauliString_mem_highSet
public import Theorems.hex_86.hex_17.Thm_Lean4LPD_PauliString_mem_support
public import Theorems.hex_b1.hex_d8.Thm_Lean4LPD_PauliString_oneLayer_cons
public import Theorems.hex_bb.hex_a1.Thm_Lean4LPD_PauliString_oneLayer_nil
public import Theorems.hex_bc.hex_8e.Thm_Lean4LPD_PauliString_pauliNorm_sq
public import Theorems.hex_d5.hex_74.Thm_Lean4LPD_PauliString_phaseMul_eq_phaseMul_iff
public import Theorems.hex_7a.hex_21.Thm_Lean4LPD_PauliString_phaseMul_eq_self_iff
public import Theorems.hex_29.hex_7a.Thm_Lean4LPD_PauliString_phaseMul_phase
public import Theorems.hex_95.hex_9e.Thm_Lean4LPD_PauliString_phaseMul_x
public import Theorems.hex_30.hex_cb.Thm_Lean4LPD_PauliString_phaseMul_z
public import Theorems.hex_f8.hex_2b.Thm_Lean4LPD_PauliString_phaseMul_zero
public import Theorems.hex_66.hex_0c.Thm_Lean4LPD_PauliString_reachable_cons
public import Theorems.hex_bd.hex_72.Thm_Lean4LPD_PauliString_reachable_nil
public import Theorems.hex_0b.hex_1e.Thm_Lean4LPD_PauliString_restr_apply
public import Theorems.hex_6d.hex_d2.Thm_Lean4LPD_PauliString_restr_univ
public import Theorems.hex_c5.hex_cb.Thm_Lean4LPD_PauliString_self_mem_branch
public import Theorems.hex_02.hex_e5.Thm_Lean4LPD_PauliString_site_mul
public import Theorems.hex_48.hex_bd.Thm_Lean4LPD_PauliString_site_one
public import Theorems.hex_d3.hex_2c.Thm_Lean4LPD_PauliString_site_phaseMul
public import Theorems.hex_7d.hex_57.Thm_Lean4LPD_PauliString_support_phaseMul
public import Theorems.hex_e7.hex_17.Thm_Lean4LPD_PauliString_sympForm_mul_self_right
public import Theorems.hex_00.hex_49.Thm_Lean4LPD_PauliString_sympForm_phaseMul_left
public import Theorems.hex_00.hex_88.Thm_Lean4LPD_PauliString_sympForm_phaseMul_right
public import Theorems.hex_5b.hex_6a.Thm_Lean4LPD_PauliString_sympForm_self
public import Theorems.hex_39.hex_d3.Thm_Lean4LPD_PauliString_toMatrix_one
public import Theorems.hex_7a.hex_91.Thm_Lean4LPD_PauliString_toMatrix_phaseMul
public import Theorems.hex_61.hex_73.Thm_Lean4LPD_PauliString_weight_one
public import Theorems.hex_b0.hex_04.Thm_Lean4LPD_PauliString_weight_phaseMul
public import Theorems.hex_eb.hex_14.Thm_Lean4LPD_PauliString_wt_cls
public import Theorems.hex_31.hex_88.Thm_Lean4LPD_conj_negOnePow
public import Theorems.hex_7e.hex_2e.Thm_Lean4LPD_iPow_signPhase
public import Theorems.hex_06.hex_81.Thm_Lean4LPD_iPow_two
public import Theorems.hex_01.hex_70.Thm_Lean4LPD_negOnePow_mul_self
public import Theorems.hex_8c.hex_c0.Thm_Lean4LPD_negOnePow_one
public import Theorems.hex_ab.hex_8e.Thm_Lean4LPD_negOnePow_zero
public import Theorems.hex_c7.hex_60.Thm_Lean4LPD_norm_iPow
public import Theorems.hex_a3.hex_18.Thm_Lean4LPD_rungWeight_one
public import Theorems.hex_31.hex_9d.Thm_Lean4LPD_star_negOnePow
attribute [local simp] Lean4LPD.PauliString.cls_fst
attribute [local simp] Lean4LPD.PauliString.cls_herm
attribute [local simp] Lean4LPD.PauliString.cls_snd
attribute [local simp] Lean4LPD.PauliString.coeffVec_apply
attribute [local simp] Lean4LPD.PauliString.cover_nil
attribute [local simp] Lean4LPD.PauliString.herm_x
attribute [local simp] Lean4LPD.PauliString.herm_z
attribute [local simp] Lean4LPD.PauliString.mem_antiSites
attribute [local simp] Lean4LPD.PauliString.mem_highSet
attribute [local simp] Lean4LPD.PauliString.mem_support
attribute [local simp] Lean4LPD.PauliString.oneLayer_cons
attribute [local simp] Lean4LPD.PauliString.oneLayer_nil
attribute [local simp] Lean4LPD.PauliString.pauliNorm_sq
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_phaseMul_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_eq_self_iff
attribute [local simp] Lean4LPD.PauliString.phaseMul_phase
attribute [local simp] Lean4LPD.PauliString.phaseMul_x
attribute [local simp] Lean4LPD.PauliString.phaseMul_z
attribute [local simp] Lean4LPD.PauliString.phaseMul_zero
attribute [local simp] Lean4LPD.PauliString.reachable_cons
attribute [local simp] Lean4LPD.PauliString.reachable_nil
attribute [local simp] Lean4LPD.PauliString.restr_apply
attribute [local simp] Lean4LPD.PauliString.restr_univ
attribute [local simp] Lean4LPD.PauliString.self_mem_branch
attribute [local simp] Lean4LPD.PauliString.site_mul
attribute [local simp] Lean4LPD.PauliString.site_one
attribute [local simp] Lean4LPD.PauliString.site_phaseMul
attribute [local simp] Lean4LPD.PauliString.support_phaseMul
attribute [local simp] Lean4LPD.PauliString.sympForm_mul_self_right
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_left
attribute [local simp] Lean4LPD.PauliString.sympForm_phaseMul_right
attribute [local simp] Lean4LPD.PauliString.sympForm_self
attribute [local simp] Lean4LPD.PauliString.toMatrix_one
attribute [local simp] Lean4LPD.PauliString.toMatrix_phaseMul
attribute [local simp] Lean4LPD.PauliString.weight_one
attribute [local simp] Lean4LPD.PauliString.weight_phaseMul
attribute [local simp] Lean4LPD.PauliString.wt_cls
attribute [local simp] Lean4LPD.conj_negOnePow
attribute [local simp] Lean4LPD.iPow_signPhase
attribute [local simp] Lean4LPD.iPow_two
attribute [local simp] Lean4LPD.negOnePow_mul_self
attribute [local simp] Lean4LPD.negOnePow_one
attribute [local simp] Lean4LPD.negOnePow_zero
attribute [local simp] Lean4LPD.norm_iPow
attribute [local simp] Lean4LPD.rungWeight_one
attribute [local simp] Lean4LPD.star_negOnePow


attribute [local simp] Lean4LPD.PauliString.stayAct_apply
attribute [local simp] Lean4LPD.PauliString.jumpAct_apply
attribute [local simp] Lean4LPD.PauliString.stayAct_zero
attribute [local simp] Lean4LPD.PauliString.jumpAct_zero
attribute [local simp] Lean4LPD.PauliString.mem_antiLayer

set_option autoImplicit true
@[expose] public section
public section
open Lean4LPD Lean4LPD.PauliString
open Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {n : ℕ}
namespace Lean4LPD.PauliString
theorem _root_.solution (L : List (PauliString n × ℝ)) {kh w w' j : ℕ}
    (hk : ∀ g ∈ L, weight g.1 ≤ kh) (hw : w' + j * (kh - 1) ≤ w)
    (y : EuclideanSpace ℂ (PauliIndex n)) :
    Lean4LPD.clm (layerInflowMatrix L w j) y
      = Lean4LPD.clm (layerInflowMatrix L w j) (restr (highSet n w') y) := by
  classical
  ext p
  change (∑ q, layerInflowMatrix L w j p q * y.ofLp q)
    = ∑ q, layerInflowMatrix L w j p q * (restr (highSet n w') y).ofLp q
  apply Finset.sum_congr rfl
  intro q _
  rw [restr_apply]
  by_cases hq : w' < wt q
  · rw [if_pos (mem_highSet.2 hq)]
  · rw [if_neg (fun h => hq (mem_highSet.1 h)), mul_zero]
    have hz : layerInflowMatrix L w j p q = 0 := by
      unfold layerInflowMatrix
      split
      next h =>
        exact layerJump_single_eq_zero_of_weight_lt L hk j p q
          (lt_of_le_of_lt ((Nat.add_le_add_right (Nat.le_of_not_gt hq) _).trans hw) h.1)
      · rfl
    rw [hz, zero_mul]
end Lean4LPD.PauliString
