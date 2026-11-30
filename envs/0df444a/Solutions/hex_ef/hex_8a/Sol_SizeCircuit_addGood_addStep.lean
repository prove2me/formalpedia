-- Prove2me | solution 1 for SizeCircuit.addGood_addStep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:35:04.46052+00:00
-- url     : https://prove2.me/submissions/d4744694-228d-4a67-a66d-3665670fdc88

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_40.hex_dd.Def_SizeCircuit_CircuitDefs
import Mathlib.Tactic
import Definitions.hex_72.hex_ee.Def_SizeCircuit_Addition
import Theorems.hex_15.hex_02.Thm_SizeCircuit_addStep_three
import Theorems.hex_20.hex_29.Thm_SizeCircuit_addStep_two
import Theorems.hex_58.hex_7f.Thm_SizeCircuit_addStep_one
import Theorems.hex_79.hex_36.Thm_SizeCircuit_wfa_fullAdder
import Theorems.hex_b4.hex_83.Thm_SizeCircuit_wfa_halfAdder
import Theorems.hex_29.hex_8a.Thm_SizeCircuit_length_fullAdder
import Theorems.hex_82.hex_9c.Thm_SizeCircuit_length_halfAdder
import Theorems.hex_f0.hex_29.Thm_CircuitLowerBound_Blocks_wfa_append
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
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
open SizeCircuit
open Groundwork CircuitLowerBound CircuitLowerBound.Blocks
namespace SizeCircuit
theorem _root_.solution {n : ℕ} {st : AddState} (h : AddGood n st) : AddGood n (addStep n st) := by
  obtain ⟨cur, nxt, dig, K⟩ := st
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  dsimp only at h1 h2 h3 h4 h5
  rcases cur with _ | ⟨a, _ | ⟨u, _ | ⟨w, r⟩⟩⟩
  · exact ⟨h1, h2, h3, h4, h5⟩
  · rw [addStep_one]
    refine ⟨h2, fun x hx => absurd hx List.not_mem_nil, fun x hx => ?_, h4, fun _ => rfl⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact h3 x hx
    · exact h1 x hx
  · rw [addStep_two]
    have hl : (K ++ halfAdder a u).length = K.length + 2 := by rw [List.length_append, length_halfAdder]
    have ha := h1 a (by simp)
    have hu := h1 u (by simp)
    refine ⟨fun x hx => ?_, fun x hx => absurd hx List.not_mem_nil, fun x hx => ?_, (wfa_append n K _).2 ⟨h4, wfa_halfAdder ha hu⟩,
      fun h => absurd h (List.cons_ne_nil _ _)⟩
    · dsimp only at hx ⊢
      rw [hl]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h2 x hx
        omega
    · dsimp only at hx ⊢
      rw [hl]
      rcases List.mem_append.1 hx with hx | hx
      · have := h3 x hx
        omega
      · rw [List.mem_singleton.1 hx]
        omega
  · rw [addStep_three]
    have hl : (K ++ fullAdder (n + K.length) a u w).length = K.length + 5 := by rw [List.length_append, length_fullAdder]
    have ha := h1 a (by simp)
    have hu := h1 u (by simp)
    have hw := h1 w (by simp)
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, (wfa_append n K _).2 ⟨h4, wfa_fullAdder ha hu hw⟩,
      fun h => absurd h (List.cons_ne_nil _ _)⟩
    · dsimp only at hx ⊢
      rw [hl]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h1 x (by simp [hx])
        omega
    · dsimp only at hx ⊢
      rw [hl]
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := h2 x hx
        omega
    · dsimp only at hx ⊢
      rw [hl]
      have := h3 x hx
      omega
end SizeCircuit
