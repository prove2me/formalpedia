-- Prove2me | solution 1 for ExplicitCost.answer_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:10:22.546731+00:00
-- url     : https://prove2.me/submissions/93984846-9bea-4226-8a71-08c5bfd210bd

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_83.hex_42.Def_CountedRecursion_RowFactorRun
import Definitions.hex_9f.hex_31.Def_CountedRecursion_ParentSize
import Mathlib.Tactic
import Definitions.hex_2b.hex_10.Def_CountedRecursion_BothNetworks
import Theorems.hex_48.hex_44.Thm_ExplicitCost_cost_le
import Theorems.hex_fc.hex_3f.Thm_ExplicitCost_room_le
import Theorems.hex_a6.hex_87.Thm_ExplicitCost_size_row_le
import Theorems.hex_af.hex_40.Thm_ExplicitCost_size_sq_le
import Theorems.hex_11.hex_c8.Thm_Eight_SecNetworks_size_word
import Theorems.hex_be.hex_67.Thm_ExplicitCost_branch_within_inl
import Theorems.hex_da.hex_6b.Thm_ExplicitCost_branch_within_inr
import Theorems.hex_77.hex_98.Thm_ExplicitCost_c_eq
import Theorems.hex_53.hex_ac.Thm_ExplicitCost_lift_within
import Theorems.hex_a0.hex_3a.Thm_ExplicitCost_mapOut_within
import Theorems.hex_f9.hex_08.Thm_ExplicitCost_mem_S_iff
import Theorems.hex_1e.hex_48.Thm_ExplicitCost_nMemb_self
import Theorems.hex_aa.hex_b3.Thm_ExplicitCost_pG_mk
import Theorems.hex_a2.hex_f6.Thm_ExplicitCost_pLam_mk
import Theorems.hex_93.hex_27.Thm_ExplicitCost_pLists_mk
import Theorems.hex_60.hex_a4.Thm_ExplicitCost_pTr_mk
import Theorems.hex_79.hex_ee.Thm_ExplicitCost_pY_mk
import Theorems.hex_e8.hex_d0.Thm_ExplicitCost_pattern_c_le
import Theorems.hex_de.hex_a0.Thm_ExplicitCost_rowFactor_within
import Theorems.hex_48.hex_cd.Thm_ExplicitCost_rowPair_within
import Theorems.hex_e7.hex_76.Thm_ExplicitCost_rowWeight_within
import Theorems.hex_08.hex_5f.Thm_ExplicitCost_size_mkParent_le
import Theorems.hex_01.hex_a5.Thm_ExplicitCost_size_nat_of_lt
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_ad.hex_bc.Thm_Groundwork_PB_const
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_33.hex_b3.Thm_Groundwork_Prog_Evaluator_Correct_mono
import Theorems.hex_12.hex_bd.Thm_Groundwork_Prog_NetE_size_word
import Theorems.hex_3f.hex_fb.Thm_Groundwork_Prog_PNet_Presents_mono
import Theorems.hex_dd.hex_1a.Thm_Groundwork_Prog_size_word
import Theorems.hex_00.hex_11.Thm_Groundwork_Sparsify_StackOK_mem
import Theorems.hex_24.hex_b0.Thm_Groundwork_Stepped_Reaches_mono
import Theorems.hex_5c.hex_d1.Thm_Groundwork_Stepped_Runs_mono
import Theorems.hex_9e.hex_75.Thm_Groundwork_Stepped_const_runs
import Theorems.hex_f6.hex_58.Thm_Groundwork_Stepped_mapIn_runs
import Theorems.hex_b3.hex_da.Thm_Groundwork_TM_Frag_Within_mono
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_76.hex_03.Thm_Groundwork_Unary_const
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_4a.hex_62.Thm_Paper_Achievable_mono
import Theorems.hex_86.hex_ab.Thm_QueryMachines_QueryMachine_Reaches_mono
import Theorems.hex_98.hex_b7.Thm_QueryMachines_QueryMachine_Runs_mono
import Theorems.hex_67.hex_cb.Thm_QueryMachines_QueryMachine_WithinFrom_mono
import Theorems.hex_73.hex_a2.Thm_QueryMachines_QueryMachine_Within_mono
import Theorems.hex_61.hex_bc.Thm_QueryMachines_QueryMachine_close_bind
import Theorems.hex_12.hex_c1.Thm_QueryMachines_QueryMachine_close_both
import Theorems.hex_35.hex_c8.Thm_QueryMachines_QueryMachine_close_branch
import Theorems.hex_de.hex_be.Thm_QueryMachines_QueryMachine_close_const
import Theorems.hex_87.hex_71.Thm_QueryMachines_QueryMachine_close_foldRange
import Theorems.hex_73.hex_a7.Thm_QueryMachines_QueryMachine_close_foldWhile
import Theorems.hex_b0.hex_35.Thm_QueryMachines_QueryMachine_close_gated
import Theorems.hex_88.hex_da.Thm_QueryMachines_QueryMachine_close_ite
import Theorems.hex_18.hex_5e.Thm_QueryMachines_QueryMachine_close_lift
import Theorems.hex_e2.hex_21.Thm_QueryMachines_QueryMachine_close_mapAsk
import Theorems.hex_ac.hex_74.Thm_QueryMachines_QueryMachine_close_mapIn
import Theorems.hex_81.hex_ff.Thm_QueryMachines_QueryMachine_close_mapOut
import Theorems.hex_65.hex_91.Thm_QueryMachines_QueryMachine_close_optBind
import Theorems.hex_10.hex_54.Thm_QueryMachines_QueryMachine_close_prodRange
import Theorems.hex_8c.hex_24.Thm_QueryMachines_QueryMachine_close_query
import Theorems.hex_bd.hex_86.Thm_QueryMachines_QueryMachine_close_subst
import Theorems.hex_06.hex_b8.Thm_QueryMachines_QueryMachine_close_sumRange
import Theorems.hex_fd.hex_05.Thm_Sat3_DecidesTM_mono
import Theorems.hex_ec.hex_f1.Thm_Sat3_InRateTM_mono
import Theorems.hex_0f.hex_20.Thm_Sat3_InTimeTM_mono
import Theorems.hex_43.hex_63.Thm_SingleBitPieces_Level_Presents_nMemb_self
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit
attribute [local simp] QueryMachines.QueryMachine.close_bind
attribute [local simp] QueryMachines.QueryMachine.close_both
attribute [local simp] QueryMachines.QueryMachine.close_branch
attribute [local simp] QueryMachines.QueryMachine.close_const
attribute [local simp] QueryMachines.QueryMachine.close_foldRange
attribute [local simp] QueryMachines.QueryMachine.close_foldWhile
attribute [local simp] QueryMachines.QueryMachine.close_gated
attribute [local simp] QueryMachines.QueryMachine.close_ite
attribute [local simp] QueryMachines.QueryMachine.close_lift
attribute [local simp] QueryMachines.QueryMachine.close_mapAsk
attribute [local simp] QueryMachines.QueryMachine.close_mapIn
attribute [local simp] QueryMachines.QueryMachine.close_mapOut
attribute [local simp] QueryMachines.QueryMachine.close_optBind
attribute [local simp] QueryMachines.QueryMachine.close_prodRange
attribute [local simp] QueryMachines.QueryMachine.close_query
attribute [local simp] QueryMachines.QueryMachine.close_subst
attribute [local simp] QueryMachines.QueryMachine.close_sumRange



set_option autoImplicit false
section
section
open ExplicitCost
open Finset Groundwork Groundwork.Prog Groundwork.Prog.NetE Groundwork.Grid PaddedDescent.F ClauseBound.Alg ClauseBound.Alg.GridNet ClauseBound.Alg.GridPresents Eight Eight.SecNetworks Eight.Level Eight.ViaGrouping Paper QueryMachines Printed
variable {ρ : ℝ} {D : PiecesCounted.Data} {c x₀ K g lam B y x tq Lam : ℕ} {tr : Bool} {W : ℕ → List Bool → ℤ}
namespace ExplicitCost
theorem _root_.solution (hPP : PairIsProduct) (hLA : ListsAgree) (hS : Setting ρ c x₀ D) (hg : 2 ≤ g) (hK : K ≤ g) (hlam : 1 ≤ lam) (hLam : lam ≤ Lam) (hB : 1 ≤ B) (hW : ∀ w < g * g, ∀ z ∈ words ((g * g - 1) * lam), |W w z| < 2 ^ B)
    (hy : y < #(D.fam lam).I ^ nRectG g g) (hx : x < K ^ g) {q : NetQuery} {v : ℤ} (hq : netOracle (patternNet D c g tr lam y W) q = some v) :
    (gridProcsData c).answer.Within (upOracle D g lam Lam W) (upPrices c tq) (mkParent D K g lam B tr y x, q) ((askCost c lam + tq) * Xi g lam B ^ (2 * c + 6)) (Xi g lam B ^ (2 * c + 6)) v := by
  have hsp := size_mkParent_le hS tr hK hg hlam hB hy hx
  have hm := nMemb_self g tr
  have hgg := size_sq_le g
  have hsg : size g ≤ g + 1 := size_nat_of_lt Nat.lt_two_pow_self
  have hgle : g ≤ g * g := Nat.le_mul_of_pos_left _ (by omega)
  rcases q with q | q | q | q
  · -- is z ∈ S_a?
    simp only [netOracle] at hq
    split_ifs at hq with h1 h2 h3
    swap
    · refine absurd ((mem_S_iff _ _).2 ?_) h3
      rw [h2, hm]
      change g ^ 3 * lam = _
      ring
    rw [← Option.some.inj hq]
    have r0 : (Stepped.mapIn (fun _ : Parent × WQ => ()) (Stepped.const true)).Runs (mkParent D K g lam B tr y x, q) 1 (max (size ()) (size true) + 1) true :=
      Stepped.mapIn_runs (f := fun _ : Parent × WQ => ()) (Stepped.const_runs true ())
    have r : (QueryMachine.mapOut (gridProcsData c).mem fun b => if b = true then (1 : ℤ) else 0).Within (upOracle D g lam Lam W) (upPrices c tq) (mkParent D K g lam B tr y x, q) 1 (max (size ()) (size true) + 1) 1 :=
      mapOut_within (g := fun b : Bool => if b = true then (1 : ℤ) else 0) (lift_within r0)
    refine (branch_within_inl (sel := dist) rfl r).mono (cost_le hg hlam hB (Or.inr (Or.inr le_rfl))) (room_le (sp := 0) (sQ := 0) hg hlam hB (Nat.zero_le _) (Nat.zero_le _) ?_)
    simp only [size_unit, size_bool]
    omega
  · -- W_a(z)
    simp only [netOracle] at hq
    split_ifs at hq with h1 h2
    rw [← Option.some.inj hq]
    have hz := (mem_S_iff _ _).1 h2
    have r := rowWeight_within (D := D) (c := c) (y := y) (tq := tq) (Lam := Lam) (p := mkParent D K g lam B tr y x) pG_mk pLam_mk pTr_mk (by omega) hW ⟨q.1, h1⟩ hz
    refine (branch_within_inr (sel := dist) rfl (branch_within_inl (sel := dist) rfl r)).mono (cost_le hg hlam hB (Or.inr (Or.inl le_rfl)))
      (room_le (sp := size (mkParent D K g lam B tr y x)) (sQ := size q) hg hlam hB hsp ?_ ?_)
    · have s1 : size q.1 ≤ g + 1 := size_row_le (⟨q.1, h1⟩ : Fin (nParts g g tr))
      have s2 := Eight.SecNetworks.size_word q.2
      rw [hz, hm] at s2
      have e : size q = size q.1 + size q.2 := rfl
      omega
    · have e : size (mkParent D K g lam B tr y x, ((⟨q.1, h1⟩ : Fin (nParts g g tr)).val, q.2)) = size (mkParent D K g lam B tr y x) + size q := rfl
      omega
  · -- Ψ_{a,b}(z, z')
    simp only [netOracle] at hq
    split_ifs at hq with h1 h2
    rw [← Option.some.inj hq]
    have hab : (⟨q.1.1, h1.1⟩ : Fin (nParts g g tr)) ≠ ⟨q.1.2, h1.2⟩ := fun e => h2.1 (congrArg Fin.val e)
    have r := rowPair_within hPP hLA (W := W) (tq := tq) (p := mkParent D K g lam B tr y x) pG_mk pLam_mk pTr_mk pY_mk pLists_mk hS hg hlam hLam hy hab h2.2.1 h2.2.2
    refine (branch_within_inr (sel := dist) rfl (branch_within_inr (sel := dist) rfl (branch_within_inl (sel := dist) rfl r))).mono (cost_le hg hlam hB (Or.inl le_rfl))
      (room_le (sp := size (mkParent D K g lam B tr y x)) (sQ := size q) hg hlam hB hsp ?_ ?_)
    · have s1 : size q.1.1 ≤ g + 1 := size_row_le (⟨q.1.1, h1.1⟩ : Fin (nParts g g tr))
      have s1' : size q.1.2 ≤ g + 1 := size_row_le (⟨q.1.2, h1.2⟩ : Fin (nParts g g tr))
      have s2 := Eight.SecNetworks.size_word q.2.1
      have s2' := Eight.SecNetworks.size_word q.2.2
      rw [(mem_S_iff _ _).1 h2.2.1, hm] at s2
      rw [(mem_S_iff _ _).1 h2.2.2, hm] at s2'
      have e : size q = (size q.1.1 + size q.1.2) + (size q.2.1 + size q.2.2) := rfl
      omega
    · have e : size (mkParent D K g lam B tr y x, (((⟨q.1.1, h1.1⟩ : Fin (nParts g g tr)).val, (⟨q.1.2, h1.2⟩ : Fin (nParts g g tr)).val), (q.2.1, q.2.2))) = size (mkParent D K g lam B tr y x) + size q := rfl
      omega
  · -- f_{a,b}(z, θ)
    simp only [netOracle] at hq
    split_ifs at hq with h1 h2
    rw [← Option.some.inj hq]
    have hab : (⟨q.1.1, h1.1⟩ : Fin (nParts g g tr)) ≠ ⟨q.1.2, h1.2⟩ := fun e => h2.1 (congrArg Fin.val e)
    have hz := (mem_S_iff _ _).1 h2.2.1
    have hθ : q.2.2.length = capG (piecesOf D c) g g tr 0 lam y q.1.1 q.1.2 := (mem_words.1 h2.2.2).trans (c_eq hab)
    have r := rowFactor_within hLA (W := W) (tq := tq) (p := mkParent D K g lam B tr y x) pG_mk pLam_mk pTr_mk pY_mk pLists_mk hS (by omega) hlam hLam hab hz hθ
    refine (branch_within_inr (sel := dist) rfl (branch_within_inr (sel := dist) rfl (branch_within_inr (sel := dist) rfl r))).mono (cost_le hg hlam hB (Or.inl le_rfl))
      (room_le (sp := size (mkParent D K g lam B tr y x)) (sQ := size q) hg hlam hB hsp ?_ ?_)
    · have s1 : size q.1.1 ≤ g + 1 := size_row_le (⟨q.1.1, h1.1⟩ : Fin (nParts g g tr))
      have s1' : size q.1.2 ≤ g + 1 := size_row_le (⟨q.1.2, h1.2⟩ : Fin (nParts g g tr))
      have s2 := Eight.SecNetworks.size_word q.2.1
      have s2' := Eight.SecNetworks.size_word q.2.2
      have hc := pattern_c_le (y := y) (W := W) hS hlam (⟨q.1.1, h1.1⟩ : Fin (nParts g g tr)) ⟨q.1.2, h1.2⟩
      rw [hz, hm] at s2
      rw [mem_words.1 h2.2.2] at s2'
      have h3 : g ^ 2 * lam ≤ g * (g * g) * lam := by
        calc g ^ 2 * lam = 1 * (g * g) * lam := by ring
          _ ≤ g * (g * g) * lam := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have e : size q = (size q.1.1 + size q.1.2) + (size q.2.1 + size q.2.2) := rfl
      omega
    · have e : size (mkParent D K g lam B tr y x, (((⟨q.1.1, h1.1⟩ : Fin (nParts g g tr)).val, (⟨q.1.2, h1.2⟩ : Fin (nParts g g tr)).val), (q.2.1, q.2.2))) = size (mkParent D K g lam B tr y x) + size q := rfl
      omega
end ExplicitCost
