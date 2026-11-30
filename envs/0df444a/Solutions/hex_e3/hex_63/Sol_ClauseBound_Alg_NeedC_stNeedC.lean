-- Prove2me | solution 1 for ClauseBound.Alg.NeedC.stNeedC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:00:17.046197+00:00
-- url     : https://prove2.me/submissions/59927df3-9d19-4e05-b4a7-7035fccb7b22

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_29.hex_cc.Def_ClauseBound_Alg_Interfaces
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Theorems.hex_e7.hex_e8.Thm_ClauseBound_Alg_NeedC_needFin_foldl
import Theorems.hex_97.hex_8f.Thm_ClauseBound_Alg_NeedC_len_some_le
import Theorems.hex_0c.hex_ec.Thm_ClauseBound_Alg_NeedC_foldl_none
import Theorems.hex_ba.hex_fd.Thm_ClauseBound_Alg_NeedC_eq_of_foldl_eq_some
import Theorems.hex_2e.hex_fd.Thm_ClauseBound_Alg_NeedC_foldl_eq_some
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
import Theorems.hex_b4.hex_17.Thm_PaddedDescent_F_cap_eq
attribute [local fun_prop] Groundwork.PolyT.length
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
open ClauseBound ClauseBound.Alg ClauseBound.Alg.NeedC
open Groundwork PaddedDescent.F
namespace ClauseBound.Alg.NeedC
theorem _root_.solution (P : PiecesF) : StNeedC P := by
  intro b Kup lam B sched
  have ht : tot P ((List.replicate lam (), B), (1, 1), (Kup, 0)) sched = needG P Kup lam B 1 1 sched := by
    simp only [tot, List.length_replicate]
    exact max_eq_right (Nat.zero_le _)
  constructor
  · intro v hv
    unfold needC at hv
    obtain ⟨st', h1, h2⟩ := Option.bind_eq_some_iff.1 hv
    by_cases hl : len (some (((List.replicate lam (), B), (1, 1), (Kup, 0)) : NState)) ≤ (List.replicate (100 * (b.length + 2)) ()).length
    · rw [cap_eq hl] at h1
      have h3 := eq_of_foldl_eq_some P _ sched _ _ h1
      split_ifs at h2
      rw [← Option.some.inj h2, h3, needFin_foldl, ht]
    · rw [show cap (List.replicate (100 * (b.length + 2)) ()) none (some (((List.replicate lam (), B), (1, 1), (Kup, 0)) : NState)) = none from
        if_neg hl, foldl_none] at h1
      cases h1
  · intro h
    have hp : 100 * (b.length + 2) ≤ (List.replicate (100 * (b.length + 2)) ()).length := by rw [List.length_replicate]
    rw [← ht] at h
    unfold needC
    rw [cap_eq ((len_some_le P _ sched h).trans hp), foldl_eq_some P hp sched _ h, Option.bind_some, needFin_foldl, if_pos h, ht]
end ClauseBound.Alg.NeedC
