-- Prove2me | solution 1 for CountKSat.stProgC
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T22:35:05.732525+00:00
-- url     : https://prove2.me/submissions/fc5c9d93-881b-457e-96db-009acd7b2ee8

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_4b.hex_54.Def_CountKSat_Interfaces
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Mathlib.Tactic.Ring
import Definitions.hex_97.hex_51.Def_CountKSat_ProgC
import Theorems.hex_e4.hex_ea.Thm_CountKSat_ProgC_sparsifiesC_of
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
import Theorems.hex_36.hex_f8.Thm_WidthK_ProgMain_iface
import Theorems.hex_a9.hex_a5.Thm_WidthK_ProgMain_mem_toFin
import Theorems.hex_0f.hex_82.Thm_WidthK_Refine_mem_toFin
import Theorems.hex_7e.hex_91.Thm_WidthK_Refine_stRefines
import Theorems.hex_2d.hex_75.Thm_WidthK_stBetaSum
import Theorems.hex_cc.hex_4b.Thm_WidthK_stHeavyEq
import Theorems.hex_d8.hex_f6.Thm_WidthK_stLeafCard
import Theorems.hex_de.hex_48.Thm_WidthK_stLeafCount
import Theorems.hex_70.hex_38.Thm_WidthK_stLightEq
import Theorems.hex_69.hex_c3.Thm_WidthK_stNodeBound
import Theorems.hex_2c.hex_92.Thm_WidthK_stNodeRoot
import Theorems.hex_2d.hex_1f.Thm_WidthK_stNodeStep
import Theorems.hex_e2.hex_c2.Thm_WidthK_stSatIff
import Theorems.hex_1c.hex_46.Thm_WidthK_stThr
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
open CountKSat
open Finset Groundwork Groundwork.Prog Groundwork.Sparsify WidthK WidthK.Prog
namespace CountKSat
theorem _root_.solution (hSC : StStepCount) (hRC : StRootCount) (hSL : StSumLeaves) : StProgC := by
  intro τ k ε hτ hε n ψ hψ
  have hθ : ∀ i, 1 ≤ theta τ i := (stThr τ hτ).pos
  have hI := ProgMain.iface stNodeRoot stNodeStep stNodeBound stLeafCard stLightEq stHeavyEq stSatIff stThr stBetaSum hτ k n
  have hOk : ProgMain.Ok k n (toFin ψ) := by
    intro X hX
    obtain ⟨C, hC, rfl⟩ := ProgMain.mem_toFin.1 hX
    obtain ⟨a, b, c⟩ := hψ C hC
    refine ⟨fun l hl => ?_, (List.toFinset_nonempty_iff C).2 a, (List.toFinset_card_le C).trans b⟩
    rw [ProgMain.litsBelow, Finset.mem_product, Finset.mem_range]
    exact ⟨c l (List.mem_toFinset.1 hl), Finset.mem_univ _⟩
  have hT : k * n < (k * n / τ + 1) * τ := by
    calc k * n < τ * (k * n / τ + 1) := Nat.lt_mul_div_succ (k * n) (by omega : 0 < τ)
      _ = (k * n / τ + 1) * τ := Nat.mul_comm _ _
  obtain ⟨c1, c2, c3, c4⟩ := ProgC.sparsifiesC_of hSC hRC hSL hθ hI (Refine.stRefines _ k hθ) hT ψ hOk fun C hC => (hψ C hC).2
  have er : rootC (List.replicate n (), ψ) = (rootP ψ, taut n) := by simp [rootC]
  rw [er]
  refine ⟨?_, fun x hx => ?_, c3, fun i => ⟨(c4 i).1, fun x hx => ?_⟩⟩
  · exact (by exact_mod_cast c1 : ((leaves (stepC (theta τ) k) (bsum τ k * n) (rootP ψ, taut n)).length : ℝ) ≤
      ((∑ j ∈ range (k * n / τ + 1), (bsum τ k * n).choose j : ℕ) : ℝ)).trans (stLeafCount k τ ε hτ hε n)
  · obtain ⟨d1, d2, d3, d4⟩ := c2 x hx
    refine ⟨d1, d2.trans (le_of_eq ?_), d3, d4⟩
    ring
  · obtain ⟨d1, d2⟩ := (c4 i).2 x hx
    refine ⟨d1.trans ?_, d2⟩
    have e : (ψ.length + n) * (2 ^ k + k * bsum τ k + 1) =
        ψ.length * 2 ^ k + (n + k * (bsum τ k * n)) + (ψ.length * (k * bsum τ k + 1) + n * 2 ^ k) := by ring
    rw [e]
    exact Nat.le_add_right _ _
end CountKSat
