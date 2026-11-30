-- Prove2me | solution 1 for GeneralPieces.Chain.levelOK2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:12:25.379211+00:00
-- url     : https://prove2.me/submissions/7d5d034b-3be0-4036-a9e7-374094d23bc7

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_09.hex_9a.Def_GeneralPieces_Defs
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_40.hex_4c.Def_ClauseBound_Gen_Chain
import Definitions.hex_58.hex_0c.Def_ClauseBound_Gen_Rate
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_f8.hex_32.Def_GeneralPieces_Rec_Chain
import Theorems.hex_06.hex_92.Thm_GeneralPieces_Chain_total_eq_min
import Theorems.hex_de.hex_53.Thm_GeneralPieces_Chain_U_le_ubar
import Theorems.hex_3a.hex_18.Thm_GeneralPieces_Chain_K_dvd_g
import Theorems.hex_57.hex_f1.Thm_GeneralPieces_Chain_hoeffding_cond
import Theorems.hex_82.hex_e0.Thm_GeneralPieces_Chain_zetaOf_step
import Theorems.hex_a2.hex_83.Thm_ClauseBound_Gen_Rate_K_le_g
import Theorems.hex_b2.hex_61.Thm_ClauseBound_Gen_Rate_big_le_K
import Theorems.hex_34.hex_89.Thm_ClauseBound_Gen_Rate_step_D__34894c
import Theorems.hex_8d.hex_08.Thm_ClauseBound_Gen_Rate_step_K
import Theorems.hex_d5.hex_fb.Thm_ClauseBound_Gen_Rate_step_d
import Theorems.hex_10.hex_cb.Thm_ClauseBound_Gen_Rate_step_h
import Theorems.hex_ec.hex_30.Thm_ClauseBound_Gen_Rate_step_p
import Theorems.hex_8f.hex_c7.Thm_ClauseBound_Gen_Rate_step_thin
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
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
open GeneralPieces GeneralPieces.Chain
open Groundwork Groundwork.Prog PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.Rate Levels.Gen
variable {P : PiecesF} {ρ : ℝ} {c : ℕ}
namespace GeneralPieces.Chain
theorem _root_.solution (hP : Par P ρ c) (hm : P.m = 1) (x₀ : ℕ) (hx : 18 ≤ x₀) (l lam : ℕ) (hlam : 1 ≤ lam) : LevelOK2 P (step P x₀ l) lam := by
  have hK2 : 2 ≤ K x₀ l := by have := big_le_K hx l; omega
  refine ⟨by rw [step_h]; exact hP.spec 0 lam hlam, by rw [step_K]; exact hK2, by rw [step_p]; exact hK2.trans (K_le_g x₀ l), ?_,
    by rw [step_K, step_p]; exact K_dvd_g x₀ l, by rw [zetaOf_step hm, step_K, step_p]; exact hoeffding_cond x₀ l hx,
    fun _ => by rw [step_p, step_d], fun h => ?_, fun y _ _ => ?_, fun y _ h => ?_⟩
  · rw [step_D, hm]
    have : 1 ≤ 2 ^ (l + 4) := Nat.one_le_two_pow
    omega
  · rw [step_thin] at h; exact absurd h (by decide)
  · have h := U_le_ubar hP x₀ l lam y hlam
    rw [← total_eq_min] at h
    simp only [step_thin, Bool.not_false, Bool.true_and]
    unfold colSide
    simp only [step_thin, Bool.false_eq_true, if_false, step_p, step_d, step_h]
    exact h
  · rw [step_thin] at h; simp at h
end GeneralPieces.Chain
