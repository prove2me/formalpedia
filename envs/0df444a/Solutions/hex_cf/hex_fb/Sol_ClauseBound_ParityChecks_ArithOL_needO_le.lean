-- Prove2me | solution 1 for ClauseBound.ParityChecks.ArithOL.needO_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T05:20:36.855864+00:00
-- url     : https://prove2.me/submissions/fae01a88-2bf3-4a27-810b-caef409d4706

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_9b.hex_0a.Def_ClauseBound_ParityChecks_TopDefs
import Definitions.hex_b2.hex_a8.Def_ClauseBound_ParityChecks_Sizes
import Definitions.hex_30.hex_3b.Def_ClauseBound_ParityChecks_ArithAux
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_f1.hex_3a.Def_ClauseBound_TopN_ArithR
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_85.hex_b4.Def_ClauseBound_Alg_TopArith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Theorems.hex_36.hex_e6.Thm_ClauseBound_ParityChecks_ArithOL_UbO_le
import Theorems.hex_b1.hex_a8.Thm_ClauseBound_ParityChecks_ArithOL_argO_le
import Theorems.hex_11.hex_a0.Thm_ClauseBound_ParityChecks_ArithOL_lowerOR
import Theorems.hex_66.hex_54.Thm_ClauseBound_ParityChecks_ArithOL_real_coreM
import Theorems.hex_39.hex_c8.Thm_ClauseBound_ParityChecks_ArithOL_real_finalO
import Theorems.hex_db.hex_48.Thm_ClauseBound_ParityChecks_ArithOL_needO_le_sum
import Theorems.hex_1a.hex_ff.Thm_ClauseBound_Alg_TopArith_logb_le_of_le_pow
import Theorems.hex_c9.hex_f9.Thm_ClauseBound_Alg_TopArith_two_g_div
import Theorems.hex_13.hex_01.Thm_ClauseBound_ParityChecks_Params_Big_pow_le_n
import Theorems.hex_b6.hex_2e.Thm_ClauseBound_ParityChecks_one_le_PbOL
import Theorems.hex_d3.hex_cd.Thm_ClauseBound_TopN_Arith_b_le_lin
import Theorems.hex_5c.hex_83.Thm_ClauseBound_TopN_Arith_lamS_mul_le
import Theorems.hex_50.hex_6f.Thm_ClauseBound_TopN_Arith_one_le_lamS
import Theorems.hex_ed.hex_8d.Thm_ClauseBound_TopN_Arith_pow_le_n
import Theorems.hex_fe.hex_4d.Thm_ClauseBound_TopN_Arith_two_g_div
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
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
attribute [local fun_prop] Groundwork.PolyT.all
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
open ClauseBound ClauseBound.ParityChecks ClauseBound.ParityChecks.ArithOL
open Groundwork PaddedDescent PaddedDescent.F CountKSatRate ClauseBound.Alg ClauseBound.Alg.TopArith ClauseBound.TopN ClauseBound.TopN.Arith
namespace ClauseBound.ParityChecks.ArithOL
theorem _root_.solution {Idx : Type} [Enc Idx] (S : Solver Idx) (i : Idx) {e : ℝ} {C₀ k n s A₁ : ℕ} (hK : 2 ≤ S.K i) (hn17 : S.K i ^ 17 ≤ n)
    (hlt : n < S.K i ^ (17 * C₀)) (hD : 2 ^ betaN k s ≤ n + 1) (he0 : 0 < e) (he1 : e ≤ 1) (hs : 1 / (2 : ℝ) ^ s ≤ e)
    (hM : ((Wof k (S.K i) s : ℕ) : ℝ) ≤ (A₁ : ℝ) * (S.K i) * e)
    (hrate : ∀ lam B : ℕ, 1 ≤ lam → 1 ≤ B → (S.need (i, List.replicate lam (), List.replicate B ()) : ℝ) ≤
      e * (S.K i : ℝ) ^ 2 * lam + C₀ * (S.K i : ℝ) ^ 2 * Real.logb 2 (S.K i * (lam + B))) :
    (needO S k i n s : ℝ) ≤ ((354 * k * ckN k + ccO k C₀ * A₁ + 1 : ℕ) : ℝ) * n * e * ((s : ℝ) + 1) := by
  have hK1 : 1 ≤ S.K i := by omega
  have hKn : S.K i ≤ n := by simpa using pow_le_n hK1 hn17 (j := 1) (by norm_num)
  have hn1 : 1 ≤ n := hK1.trans hKn
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9⟩ := lowerOR (k := k) (s := s) (C₀ := C₀) hK hn17 hlt
  have harg := argO_le (k := k) (s := s) (C₀ := C₀) hK hn17 hlt hD
  have hlam1 := one_le_lamS hK1 (3 * S.K i ^ 8) (UbOL k (S.K i) n (2 ^ betaN k s)) (PbOL (S.K i) n (2 ^ betaN k s))
  have hlamK := lamS_mul_le (S.K i) (3 * S.K i ^ 8) (UbOL k (S.K i) n (2 ^ betaN k s)) (PbOL (S.K i) n (2 ^ betaN k s))
  have hUb := UbO_le (k := k) (K := S.K i) (s := s) hn1
  have hB1 : 1 ≤ bitsS (S.K i) (3 * S.K i ^ 8) (PbOL (S.K i) n (2 ^ betaN k s)) 0 := by
    have e1 : bitsS (S.K i) (3 * S.K i ^ 8) (PbOL (S.K i) n (2 ^ betaN k s)) 0 = PbOL (S.K i) n (2 ^ betaN k s) * (6 * S.K i ^ 7) := by
      simp [bitsS, Arith.two_g_div hK1]
    rw [e1]
    exact Nat.mul_pos (one_le_PbOL hn1 hK1) (by positivity)
  have hr := hrate _ _ hlam1 hB1
  have hsum := needO_le_sum S i hD
  have hlog : Real.logb 2 ((S.K i : ℝ) * ((lamS (S.K i) (3 * S.K i ^ 8) (UbOL k (S.K i) n (2 ^ betaN k s)) (PbOL (S.K i) n (2 ^ betaN k s)) : ℝ) +
      (bitsS (S.K i) (3 * S.K i ^ 8) (PbOL (S.K i) n (2 ^ betaN k s)) 0 : ℝ))) ≤ ((5 * (17 * C₀ * (S.K i).size) + 16 : ℕ) : ℝ) := by
    have h := logb_le_of_le_pow _ _ (Nat.mul_pos hK1 (Nat.add_pos_left hlam1 _)) harg
    push_cast at h ⊢
    exact h
  generalize S.need (i, List.replicate (lamS (S.K i) (3 * S.K i ^ 8) (UbOL k (S.K i) n (2 ^ betaN k s)) (PbOL (S.K i) n (2 ^ betaN k s))) (),
    List.replicate (bitsS (S.K i) (3 * S.K i ^ 8) (PbOL (S.K i) n (2 ^ betaN k s)) 0) ()) = nd at hr hsum
  generalize bitsS (S.K i) (3 * S.K i ^ 8) (PbOL (S.K i) n (2 ^ betaN k s)) 0 = Bt at hr hlog
  generalize lamS (S.K i) (3 * S.K i ^ 8) (UbOL k (S.K i) n (2 ^ betaN k s)) (PbOL (S.K i) n (2 ^ betaN k s)) = lam at hr hlog hsum r3 hlamK
  have rU : ((UbOL k (S.K i) n (2 ^ betaN k s) : ℕ) : ℝ) ≤ 354 * (k : ℝ) * n * ((betaN k s + 1 : ℕ) : ℝ) + ((54 * S.K i ^ 16 : ℕ) : ℝ) := by exact_mod_cast hUb
  have rL : (lam : ℝ) * (S.K i : ℝ) ^ 3 ≤ (S.K i : ℝ) ^ 3 + (S.K i : ℝ) * ((UbOL k (S.K i) n (2 ^ betaN k s) : ℕ) : ℝ) +
      ((3 * S.K i ^ 8 * PbOL (S.K i) n (2 ^ betaN k s) : ℕ) : ℝ) := by
    exact_mod_cast hlamK
  have rS : (needO S k i n s : ℝ) ≤ (((3 * S.K i ^ 8 * (S.K i).size : ℕ) : ℝ) + ((PbOL (S.K i) n (2 ^ betaN k s) * (2 * (3 * S.K i ^ 8) / S.K i + 1) : ℕ) : ℝ) +
      (((S.K i - 1) * lam : ℕ) : ℝ) + (nd : ℝ) + ((3 * S.K i ^ 8 * (3 * S.K i ^ 8) * 3 * Nat.size (blkOL (2 ^ betaN k s) * (7 * n + 1)) : ℕ) : ℝ) +
      (((3 * Nat.size (2 ^ betaN k s * n) + 3 * n.size + 12) + 2 + (betaN k s + 5 * k + 10 + (k + 3) * n.size) : ℕ) : ℝ)) + ((n / 2 ^ s : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have rb : ((betaN k s + 1 : ℕ) : ℝ) ≤ (ckN k : ℝ) * ((s : ℝ) + 1) := by
    have : betaN k s + 1 ≤ ckN k * (s + 1) := (by omega : betaN k s + 1 ≤ betaN k s + 3).trans (b_le_lin k s)
    exact_mod_cast this
  have rdiv : ((n / 2 ^ s : ℕ) : ℝ) ≤ (n : ℝ) * e := by
    have h1 : ((n / 2 ^ s : ℕ) : ℝ) ≤ (n : ℝ) / ((2 ^ s : ℕ) : ℝ) := Nat.cast_div_le
    have h2 : (n : ℝ) / ((2 ^ s : ℕ) : ℝ) = (n : ℝ) * (1 / (2 : ℝ) ^ s) := by push_cast; ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n))
  have hKr : (0 : ℝ) < (S.K i : ℝ) := by exact_mod_cast hK1
  have core := real_coreM (A := (A₁ : ℝ)) hKr he0 he1 (Nat.cast_nonneg n) (Nat.cast_nonneg C₀) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hM r1 r2 r3 r4 r5 r6 r7 r8 r9 rU rL hr hlog
  have ecc : (3 + ((3 * GO C₀ : ℕ) : ℝ) + ((55 + 354 * k + GO C₀ : ℕ) : ℝ) + (GO C₀ : ℝ) + 54 + 1 + ((C₀ * (85 * C₀ + 16) : ℕ) : ℝ) + ((27 * (4 + 17 * C₀) : ℕ) : ℝ) +
      ((17 + 51 * C₀ : ℕ) : ℝ)) * (A₁ : ℝ) = ((ccO k C₀ * A₁ : ℕ) : ℝ) := by
    unfold ccO; push_cast; ring
  rw [ecc] at core
  have hq : (1 : ℝ) ≤ (s : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    linarith
  have fin := real_finalO (ck := (ckN k : ℝ)) (q := (s : ℝ) + 1) he0.le (Nat.cast_nonneg n) (Nat.cast_nonneg k) hq (Nat.cast_nonneg _) rb core rdiv rS
  have efin : ((354 * k * ckN k + ccO k C₀ * A₁ + 1 : ℕ) : ℝ) = 354 * (k : ℝ) * (ckN k : ℝ) + ((ccO k C₀ * A₁ : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [efin]
  exact fin
end ClauseBound.ParityChecks.ArithOL
