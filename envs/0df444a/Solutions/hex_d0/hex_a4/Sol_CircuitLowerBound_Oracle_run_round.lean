-- Prove2me | solution 1 for CircuitLowerBound.Oracle.run_round
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:59:22.941973+00:00
-- url     : https://prove2.me/submissions/1428919c-4f3d-45ec-a61f-631ec1cf2a88

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_09.hex_25.Def_CircuitLowerBound_Oracle_Machine
import Mathlib.Tactic
import Definitions.hex_18.hex_30.Def_CircuitLowerBound_Oracle_Runs
import Theorems.hex_c0.hex_31.Thm_CircuitLowerBound_Oracle_run_build
import Theorems.hex_8e.hex_6f.Thm_CircuitLowerBound_Oracle_liftCfg_init
import Theorems.hex_eb.hex_74.Thm_CircuitLowerBound_Oracle_liftCfg_halt
import Theorems.hex_f7.hex_ee.Thm_CircuitLowerBound_Oracle_ns_ans
import Theorems.hex_e4.hex_07.Thm_CircuitLowerBound_Oracle_ns_io
import Theorems.hex_39.hex_00.Thm_CircuitLowerBound_Oracle_ns_sp
import Theorems.hex_9f.hex_66.Thm_CircuitLowerBound_Oracle_one_self
import Theorems.hex_20.hex_3b.Thm_CircuitLowerBound_Oracle_run_lift
import Theorems.hex_36.hex_8e.Thm_CircuitLowerBound_Oracle_run_of_iterate
import Theorems.hex_f9.hex_f3.Thm_CircuitLowerBound_Oracle_stk_inl
import Theorems.hex_e3.hex_a1.Thm_CircuitLowerBound_Oracle_stk_inr
import Theorems.hex_54.hex_21.Thm_CircuitLowerBound_Oracle_stp_of_ne
import Theorems.hex_53.hex_f4.Thm_CircuitLowerBound_Oracle_upd_ans
import Theorems.hex_08.hex_c3.Thm_CircuitLowerBound_Oracle_upd_io
import Theorems.hex_b7.hex_94.Thm_CircuitLowerBound_Oracle_upd_sp
import Theorems.hex_e9.hex_77.Thm_CircuitLowerBound_Oracle_update_inl
import Theorems.hex_7e.hex_fd.Thm_CircuitLowerBound_Oracle_update_inr
import Theorems.hex_6e.hex_f6.Thm_CircuitLowerBound_Oracle_update_one
import Theorems.hex_f2.hex_c7.Thm_Groundwork_TM_Run_one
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
attribute [local simp] CircuitLowerBound.Oracle.ns_ans
attribute [local simp] CircuitLowerBound.Oracle.ns_io
attribute [local simp] CircuitLowerBound.Oracle.ns_sp
attribute [local simp] CircuitLowerBound.Oracle.one_self
attribute [local simp] CircuitLowerBound.Oracle.stk_inl
attribute [local simp] CircuitLowerBound.Oracle.stk_inr
attribute [local simp] CircuitLowerBound.Oracle.upd_ans
attribute [local simp] CircuitLowerBound.Oracle.upd_io
attribute [local simp] CircuitLowerBound.Oracle.upd_sp
attribute [local simp] CircuitLowerBound.Oracle.update_inl
attribute [local simp] CircuitLowerBound.Oracle.update_inr
attribute [local simp] CircuitLowerBound.Oracle.update_one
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



set_option autoImplicit false
section
section
open CircuitLowerBound CircuitLowerBound.Oracle
open ENP Turing Groundwork.TM
variable {M : TM2ComputableAux Bool Bool} (O : Lang)
namespace CircuitLowerBound.Oracle
theorem _root_.solution {T : ℕ} {x ans : List Bool} {c : Bool} {w : List Bool} (h : Round M T x ans (c :: w)) :
    ∃ t ≤ 2 * ans.length + 2 * x.length + T + 6,
      Run (stp M O) ⟨some (.inr .cpA), (M.tm.initialState, none), stk M (one M.tm.k₀ []) (ns x ans.reverse [])⟩ t
        ⟨some (if c then .inr .ask else .inr .drX), (M.tm.initialState, none),
          stk M (one M.tm.k₁ (w.map M.outputAlphabet.invFun)) (ns x ans.reverse [])⟩ := by
  obtain ⟨E⟩ := h
  have r1 := run_build O (M := M) M.tm.initialState x ans
  have r2 := run_lift O (ns x ans.reverse []) (run_of_iterate E.evals_in_steps)
  rw [liftCfg_init, liftCfg_halt] at r2
  have r3 : Run (stp M O) ⟨some (.inr .after), (M.tm.initialState, none), stk M (one M.tm.k₁ ((c :: w).map M.outputAlphabet.invFun)) (ns x ans.reverse [])⟩ 1
      ⟨some (if c then .inr .ask else .inr .drX), (M.tm.initialState, none),
        stk M (one M.tm.k₁ (w.map M.outputAlphabet.invFun)) (ns x ans.reverse [])⟩ := by
    refine Run.one ?_
    rw [stp_of_ne O (by simp)]
    cases c <;> simp [prog, TM2.stepAux]
  refine ⟨_, ?_, (r1.trans r2).trans r3⟩
  have := E.steps_le_m
  omega
end CircuitLowerBound.Oracle
