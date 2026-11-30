-- Prove2me | solution 1 for ClauseBound.Inst.Half.tabOp_rep
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:48:14.0239+00:00
-- url     : https://prove2.me/submissions/d09f052c-b358-4db1-b854-834759b2391f

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_99.hex_6f.Def_ClauseBound_Inst_HalfTab
import Definitions.hex_fa.hex_d5.Def_ClauseBound_Boson_Size
import Definitions.hex_42.hex_96.Def_PaddedDescent_F_LenList
import Definitions.hex_67.hex_33.Def_ClauseBound_Inst_HalfTabSpec
import Theorems.hex_1d.hex_35.Thm_ClauseBound_Inst_Half_rep_tab
import Theorems.hex_e8.hex_61.Thm_ClauseBound_Inst_Half_len_tab_le
import Theorems.hex_14.hex_4b.Thm_ClauseBound_Inst_Half_nopE_eq
import Theorems.hex_89.hex_d7.Thm_ClauseBound_Inst_Half_oneT_rep
import Theorems.hex_c2.hex_07.Thm_ClauseBound_Inst_Half_tabOp_nil
import Theorems.hex_f2.hex_89.Thm_ClauseBound_Inst_Half_tabOp_cons
import Theorems.hex_b3.hex_b8.Thm_ClauseBound_Inst_Half_padOp_mono
import Theorems.hex_47.hex_fb.Thm_ClauseBound_Boson_abs_op_le
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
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
attribute [local fun_prop] Groundwork.PolyT.sum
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
open ClauseBound ClauseBound.Inst ClauseBound.Inst.Half
open Finset Groundwork PaddedDescent.F ClauseBound.Inst.Rec ClauseBound.Boson
namespace ClauseBound.Inst.Half
theorem _root_.solution {pad : U} {W : ℕ} {flat : List (List ℕ)} {a : List ℕ} (hW : 1 ≤ W) (hf : FlatOK W flat) (ha : ∀ n ∈ a, n ≤ W)
    (hp : padOp W flat.length a.length ≤ pad.length) : Rep flat (tabOp pad W flat a) (op a) := by
  induction a with
  | nil =>
    have hlen : len (oneT flat) ≤ pad.length := by
      refine (len_tab_le (B := 0) fun π _ σ _ => ?_).trans (by simpa [padOp] using hp)
      split_ifs <;> simp
    rw [tabOp_nil, cap_eq hlen]
    exact oneT_rep hf
  | cons n a ih =>
    have ih' := ih (fun x hx => ha x (by simp [hx])) ((padOp_mono W _ (by simp)).trans hp)
    have hE : ∀ π ∈ flat, ∀ σ ∈ flat, nopE W n flat (tabOp pad W flat a) π σ = op (n :: a) ((π.sum : ℤ) - σ.sum) π σ :=
      fun π hπ σ hσ => nopE_eq hf (ha n (by simp)) ih' hπ hσ
    have hlen : len (tab flat (nopE W n flat (tabOp pad W flat a))) ≤ pad.length := by
      refine (len_tab_le (B := (4 * W + 1) * (n :: a).length) fun π hπ σ hσ => ?_).trans hp
      rw [hE π hπ σ hσ]
      exact abs_op_le hW (n :: a) ha _ (by simpa using hf.sum_le π hπ) (by simpa using hf.sum_le σ hσ)
    rw [tabOp_cons, cap_eq hlen]
    exact rep_tab hE
end ClauseBound.Inst.Half
