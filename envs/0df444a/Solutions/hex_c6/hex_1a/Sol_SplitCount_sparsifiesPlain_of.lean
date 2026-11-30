-- Prove2me | solution 1 for SplitCount.sparsifiesPlain_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:38:51.74699+00:00
-- url     : https://prove2.me/submissions/85470a4a-f1dd-47a9-9ec6-a11230fc9bd9

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_02.hex_80.Def_SplitCount_Defs
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Definitions.hex_87.hex_3d.Def_CountKSat_StepCount
import Definitions.hex_88.hex_ef.Def_CountKSat_Walk
import Mathlib.Tactic.Tauto
import Definitions.hex_13.hex_51.Def_SplitCount_Tree
import Theorems.hex_e9.hex_28.Thm_SplitCount_leaves_map
import Theorems.hex_0b.hex_3b.Thm_SplitCount_round_iterate_map
import Theorems.hex_fd.hex_22.Thm_SplitCount_stepC_withSide
import Theorems.hex_52.hex_29.Thm_SplitCount_length_leafF_le
import Theorems.hex_af.hex_32.Thm_SplitCount_mem_leafF_withSide
import Theorems.hex_2c.hex_31.Thm_SplitCount_cntN_withSide
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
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
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.sum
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
open SplitCount
open Groundwork Groundwork.Prog Groundwork.Sparsify WidthK.Prog CountKSat Eight Eight.Width
namespace SplitCount
theorem _root_.solution {k : ℕ} {ε : ℝ} {θ : ℕ → ℕ} {Dd Bl Sk : ℕ} (h : SparsifiesC k ε (stepC θ k) Dd Bl Sk) : SparsifiesPlain k ε (stepC θ k) Dd Bl Sk := by
  intro n ψ hψ
  obtain ⟨t1, t2, t3, t4⟩ := h n ψ hψ
  obtain ⟨u, hu⟩ : ∃ u : List Unit, u = List.replicate n () := ⟨_, rfl⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : CNode, r₀ = (rootP ψ, []) := ⟨_, rfl⟩
  have hC : rootC (List.replicate n (), ψ) = withSide (taut n) r₀ := by simp [rootC, withSide, hr₀]
  have hP : rootPlain (List.replicate n (), ψ) = (u, r₀) := by rw [hu, hr₀]; rfl
  have cC := stepC_withSide θ k (taut n)
  have cP : ∀ y : CNode, stepPlain (stepC θ k) (u, y) = (stepC θ k y).map fun lh => ((u, lh.1), (u, lh.2)) := fun _ => rfl
  rw [hC] at t1 t2 t3 t4
  rw [leaves_map cC] at t1 t2 t3
  rw [hP, leaves_map (f := Prod.mk u) cP]
  obtain ⟨L, hL⟩ : ∃ L, L = leaves (stepC θ k) (Dd * n) r₀ := ⟨_, rfl⟩
  rw [← hL] at t1 t2 t3 ⊢
  refine ⟨by simpa using t1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a1, a2, a3, -⟩ := t2 _ (List.mem_map_of_mem hy)
    refine ⟨?_, hu, (length_leafF_le _ y).trans a2, fun C hC => a3 C (mem_leafF_withSide hC)⟩
    rw [cC, Option.map_eq_none_iff] at a1
    rw [cP, a1]
    rfl
  · rw [t3, List.map_map, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun y _ => cntN_withSide n n y)
  · intro i
    have eC := round_iterate_map cC i ([r₀], [])
    have eP := round_iterate_map (f := Prod.mk u) cP i ([r₀], [])
    obtain ⟨b1, b2⟩ := t4 i
    simp only [List.map_cons, List.map_nil] at eC eP
    rw [eC] at b1 b2
    rw [eP]
    refine ⟨by simpa using b1, fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨a2, a3⟩ := b2 _ (List.mem_map_of_mem hy)
    exact ⟨hu, (length_leafF_le _ y).trans a2, fun C hC => a3 C (mem_leafF_withSide hC)⟩
end SplitCount
