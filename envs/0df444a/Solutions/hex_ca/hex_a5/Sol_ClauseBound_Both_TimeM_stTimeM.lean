-- Prove2me | solution 1 for ClauseBound.Both.TimeM.stTimeM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:21:19.376804+00:00
-- url     : https://prove2.me/submissions/26423edd-ac6e-4088-b973-2be4b0d1f282

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_23.hex_f5.Def_ClauseBound_Both_Defs
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_da.hex_63.Def_ClauseBound_Both_TimeM
import Theorems.hex_03.hex_14.Thm_ClauseBound_Alg_End_eM_enc_le
import Theorems.hex_89.hex_08.Thm_ClauseBound_Alg_End_length_enc_succ_le
import Theorems.hex_4d.hex_11.Thm_ClauseBound_Alg_End_log_le_self
import Theorems.hex_a4.hex_b9.Thm_ClauseBound_Alg_End_mul_le_two_rpow
import Theorems.hex_8d.hex_78.Thm_ClauseBound_Alg_End_n_le
import Theorems.hex_e1.hex_a1.Thm_ClauseBound_Alg_End_one_le_log
import Theorems.hex_ea.hex_76.Thm_ClauseBound_Alg_End_one_le_mul_of_div_le
import Theorems.hex_3e.hex_d7.Thm_ClauseBound_Alg_End_time_le
import Theorems.hex_51.hex_bf.Thm_Groundwork_DecodeK_length_enc_succ_le
import Theorems.hex_aa.hex_e9.Thm_Groundwork_Decode_length_enc_succ_le
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_9e.hex_e8.Thm_Groundwork_PolyT_congr
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_91.hex_48.Thm_Groundwork_Prog_NetE_n_le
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
open ClauseBound ClauseBound.Both ClauseBound.Both.TimeM
open Groundwork PaddedDescent PaddedDescent.F CountKSat ClauseBound.Alg ClauseBound.Alg.End
namespace ClauseBound.Both.TimeM
theorem _root_.solution (hA : StTopArith) : StTimeM := by
  intro Idx _ S e C₀ Q hS r c₁ hr he q
  set K₀ := S.K (Q.idx 0) with hK₀
  obtain ⟨A, hA⟩ := hA Idx S e C₀ Q
  -- c₁ ≥ 1, because e is positive
  have hc : 1 ≤ c₁ := by
    rcases Nat.eq_zero_or_pos c₁ with h0 | h0
    · exfalso
      have h1 := he (K₀ ^ 9) le_rfl
      have h2 := Q.e_ge (Q.pick (root9 (K₀ ^ 9))).1.length
      have h3 : (2 : ℝ) ≤ S.K (Q.idx (Q.pick (root9 (K₀ ^ 9))).1.length) := by exact_mod_cast Q.K_two _
      have h4 : 0 < Real.logb 2 (S.K (Q.idx (Q.pick (root9 (K₀ ^ 9))).1.length)) := Real.logb_pos (by norm_num) (by linarith)
      have h5 : 0 < 1 / Real.logb 2 (S.K (Q.idx (Q.pick (root9 (K₀ ^ 9))).1.length)) ^ C₀ := by positivity
      rw [h0] at h1
      simp only [Nat.cast_zero, zero_mul] at h1
      linarith
    · exact h0
  set H : ℕ := 2 * c₁ * (3 * (c₁ + 1).factorial * 2 ^ (c₁ + 1))
  set G : ℕ := A * c₁ + c₁ * (K₀ ^ 9 + 2) ^ c₁
  refine ⟨q * 9 ^ q + q * (2 * H + G), fun k n φ hk hm hφ ho => ?_⟩
  set m := φ.length with hmd
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hrm := hr m hm
  have hr0 : 0 ≤ r m := le_trans (by have := one_le_log m; positivity) hrm
  have hX : 0 ≤ (k : ℝ) * m * r m := by positivity
  have hn := n_le hφ ho
  obtain ⟨hEn, hEt⟩ := eM_enc_le hS Q.pick hk hφ.1
  -- the exponent
  have hE : (eM S Q.pick (SatM.enc k φ) : ℝ) ≤ (G : ℝ) * ((k : ℝ) * m * r m) := by
    have hGa : ((A * c₁ : ℕ) : ℝ) * ((k : ℝ) * m * r m) ≤ (G : ℝ) * ((k : ℝ) * m * r m) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_right _ _) hX
    have hGb : ((c₁ * (K₀ ^ 9 + 2) ^ c₁ : ℕ) : ℝ) * ((k : ℝ) * m * r m) ≤ (G : ℝ) * ((k : ℝ) * m * r m) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_add_left _ _) hX
    by_cases hs : m < K₀ ^ 9
    · refine le_trans ?_ hGb
      have h1 := one_le_mul_of_div_le hc (one_le_log m) hrm
      have h2 : Real.logb 2 ((m : ℝ) + 2) ≤ ((K₀ ^ 9 + 2 : ℕ) : ℝ) := by
        refine (log_le_self m).trans ?_
        have : m + 2 ≤ K₀ ^ 9 + 2 := by omega
        exact_mod_cast this
      have h3 : Real.logb 2 ((m : ℝ) + 2) ^ c₁ ≤ ((K₀ ^ 9 + 2 : ℕ) : ℝ) ^ c₁ := pow_le_pow_left₀ (by linarith [one_le_log m]) h2 _
      have h4 : 1 ≤ ((c₁ * (K₀ ^ 9 + 2) ^ c₁ : ℕ) : ℝ) * r m := by
        refine h1.trans (mul_le_mul_of_nonneg_right ?_ hr0)
        rw [Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      calc (eM S Q.pick (SatM.enc k φ) : ℝ) ≤ ((k * m : ℕ) : ℝ) := by exact_mod_cast hEn.trans hn
        _ = (k : ℝ) * m * 1 := by push_cast; ring
        _ ≤ (k : ℝ) * m * (((c₁ * (K₀ ^ 9 + 2) ^ c₁ : ℕ) : ℝ) * r m) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = _ := by ring
    · refine le_trans ?_ hGa
      have h1 := hA k m hk (not_lt.1 hs)
      have h2 := he m (not_lt.1 hs)
      calc (eM S Q.pick (SatM.enc k φ) : ℝ) ≤ (needTop S (Q.pick (root9 m)).2 k m : ℝ) := by exact_mod_cast hEt
        _ ≤ A * k * m * e (Q.pick (root9 m)).1.length := h1
        _ ≤ A * k * m * (c₁ * r m) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by push_cast; ring
  unfold SatM.bound
  refine Nat.le_floor ?_
  have ht := time_le q (SatM.enc k φ).length (eM S Q.pick (SatM.enc k φ)) (k * m) H G hX (Nat.mul_pos hk hm)
    (length_enc_succ_le hk hm hn) (mul_le_two_rpow hc hk hm hrm) hE
  refine ht.trans (le_of_eq ?_)
  congr 2
  ring
end ClauseBound.Both.TimeM
