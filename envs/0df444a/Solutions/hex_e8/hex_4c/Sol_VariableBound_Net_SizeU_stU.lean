-- Prove2me | solution 1 for VariableBound.Net.SizeU.stU
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T07:07:09.167607+00:00
-- url     : https://prove2.me/submissions/5c264f8a-28c5-4539-9b27-fc318827d81c

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_84.hex_64.Def_VariableBound_Net_Defs
import Definitions.hex_6b.hex_9f.Def_VariableBound_Net_Tests
import Definitions.hex_30.hex_2f.Def_VariableBound_Params_Ineq
import Definitions.hex_e9.hex_31.Def_ClauseBound_ParityChecks_Binom
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_0c.hex_5c.Def_VariableBound_Net_SizeU
import Theorems.hex_8d.hex_5a.Thm_VariableBound_Net_SizeU_totP_eq
import Theorems.hex_54.hex_2b.Thm_VariableBound_Net_SizeU_adm_spec
import Theorems.hex_71.hex_f4.Thm_VariableBound_Net_SizeU_tests_le
import Theorems.hex_11.hex_90.Thm_VariableBound_Net_SizeU_one_le_k
import Theorems.hex_6e.hex_4b.Thm_VariableBound_Net_SizeU_kind_zero_le
import Theorems.hex_ae.hex_59.Thm_VariableBound_Net_SizeU_kind_one_le
import Theorems.hex_cf.hex_91.Thm_VariableBound_Net_SizeU_sum_cw_le
import Theorems.hex_07.hex_48.Thm_VariableBound_Net_SizeU_two_mul_pairs_le
import Theorems.hex_6e.hex_ee.Thm_ClauseBound_ParityChecks_Params_Big_r_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
import Theorems.hex_ab.hex_dc.Thm_VariableBound_Net_Tests_U_eq
import Theorems.hex_e9.hex_8c.Thm_VariableBound_Net_Tests_capD_eq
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



set_option autoImplicit false
section
section
open VariableBound VariableBound.Net VariableBound.Net.SizeU
open Finset Groundwork AppVariables
variable {k g n nb M : ℕ} {D : Dat} {fl : Bool} {y : ℕ}
namespace VariableBound.Net.SizeU
theorem _root_.solution (hp : ParamIneq) : StU := by
  intro k g n Δ nb M D fl y _ hS hadm
  obtain ⟨h0, h1, h2⟩ := adm_spec hadm
  have hk : 1 ≤ k := one_le_k hS.wf (Nat.zero_lt_of_lt hS.lt_m)
  obtain ⟨hT0, hT1, hI⟩ := tests_le g hk hS.wf hS.row
  have hμ0 : ∑ b ∈ range g, ∑ a ∈ range b, mu g D y a b 0 ≤ (k - 1) * (nb + 1) := by
    rw [← totP_eq]
    exact ((h2 0 (by norm_num)).1).trans (Nat.mul_le_mul_left _ h0)
  have hμ1 : ∑ b ∈ range g, ∑ a ∈ range b, mu g D y a b 1 ≤ k * M := by
    rw [← totP_eq]
    refine ((h2 1 (by norm_num)).1).trans ?_
    rw [Nat.sub_add_cancel hk]
    exact Nat.mul_le_mul_left _ h1
  have c0 := sum_cw_le g (fun a b => (tst g n D a b 0).length) (fun a b => mu g D y a b 0) (h2 0 (by norm_num)).2
  have c1 := sum_cw_le g (fun a b => (tst g n D a b 1).length) (fun a b => mu g D y a b 1) (h2 1 (by norm_num)).2
  have k0 := kind_zero_le hp hS.two hS.m_le hS.isNb hT0 hμ0
  have k1 := kind_one_le hp hS.two hS.lt_m hS.m_le hS.isNb hk hS.r_le hS.one_le hI hT1 hμ1
  have hg : 2 * ((∑ b ∈ range g, b : ℕ) : ℝ) ≤ (g : ℝ) ^ 2 := by exact_mod_cast two_mul_pairs_le g
  have hU : ((netDN g (ctx g n D y fl)).U : ℝ) =
      2 * (((∑ b ∈ range g, ∑ a ∈ range b, cw (tst g n D a b 0).length (mu g D y a b 0) : ℕ) : ℝ) +
        ((∑ b ∈ range g, ∑ a ∈ range b, cw (tst g n D a b 1).length (mu g D y a b 1) : ℕ) : ℝ)) := by
    rw [Tests.U_eq]
    simp only [Tests.capD_eq, sum_range_succ, sum_range_zero, Nat.zero_add, sum_add_distrib]
    push_cast
    ring
  rw [hU]
  linarith [k0.1, k0.2, k1.1, k1.2]
end VariableBound.Net.SizeU
