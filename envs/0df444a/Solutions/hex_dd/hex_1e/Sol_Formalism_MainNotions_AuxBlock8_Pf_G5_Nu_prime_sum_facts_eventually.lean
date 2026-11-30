-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.prime_sum_facts_eventually
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:45:31.396199+00:00
-- url     : https://prove2.me/submissions/6308bbea-50da-4039-aca6-dd09d5b6dbe0

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Theorems.hex_09.hex_1c.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_zz_arith
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ce.hex_4b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_const
import Theorems.hex_3e.hex_9f.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_log
import Theorems.hex_64.hex_66.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_pow
import Theorems.hex_1e.hex_9a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_first_bound_arith
import Theorems.hex_43.hex_ae.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_forty_le_exp_four
import Theorems.hex_aa.hex_eb.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_fourth_bound_arith
import Theorems.hex_b8.hex_99.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_k_le_x_pow_six
import Theorems.hex_44.hex_79.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ninth_bound_arith_b
import Theorems.hex_ed.hex_43.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_one_le_k
import Theorems.hex_30.hex_ef.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_rG_rE
import Theorems.hex_98.hex_44.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_second_bound_arith_a
import Theorems.hex_0b.hex_d6.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_second_bound_arith_b
import Theorems.hex_34.hex_4b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_xpow_le_exp
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nm_le_Sc
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4c.hex_2f.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
import Theorems.hex_6e.hex_1d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91
import Theorems.hex_7b.hex_5e.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5 Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
set_option maxHeartbeats 8000000
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (eps : ℝ) (K : Consts) (hK : K.Nonneg) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → adm5 D L K (eps / 48) → NumG5' D L K C (L.sc.b ^ (x ^ (-(eps / 2)))) := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have hτ : 0 < 23 * eps / 48 := by positivity
  have F1 := ev_log 14 (23 * eps / 48) hτ
  have F2 := ev_const C (23 * eps / 48) hτ
  have F3 := ev_const 10 (23 * eps / 48) hτ
  have F4 := ev_log 1 eps he0
  have F5 := ev_pow 3 eps 1 (by linarith)
  have F6 := ev_pow 14 (23 * eps / 48) eps (by linarith)
  have F7 := ev_pow 4 (eps / 3) eps (by linarith)
  have F8 := ev_pow 4 (eps / 4) eps (by linarith)
  have F9 := ev_pow 4 (eps / 2) eps (by linarith)
  have WorkedExample := ev_pow 8 0 eps he0
  have LargeParameterEstimates := ev_log 40 (eps / 3) (by positivity)
  have F12 := ev_log (2 * (Real.log 4 * C * (rE eps : ℝ))) 1 one_pos
  have InertPlaceConditions := ev_log (2 * (Real.log 4 * C)) 1 one_pos
  have F14 := ev_log (40 * C) 1 one_pos
  have F15 := ev_log (4 * C) 1 one_pos
  have F16 := ev_pow 120 eps 1 (by linarith)
  have F17 := ev_log 5 1 one_pos
  filter_upwards [F1, F2, F3, F4, F5, F6, F7, F8, F9, WorkedExample, LargeParameterEstimates, F12, InertPlaceConditions, F14, F15, F16, F17,
    eventually_ge_atTop 16, eventually_ge_atTop 120] with x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 hx16
    hx120 D L hx heps hS P h5
  clear F1 F2 F3 F4 F5 F6 F7 F8 F9 WorkedExample LargeParameterEstimates F12 InertPlaceConditions F14 F15 F16 F17
  subst hx
  subst heps
  have hx0 := sc_x_pos L.sc
  have hx1 := L.sc.one_lt_alt
  have hlx0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1.le
  have hk1 := one_le_k D
  have hk6 := k_le_x_pow_six L hS
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith only [hk1]
  obtain ⟨_, hNmSc, hSc100⟩ := Nm_le_Sc P
  obtain ⟨hSN, hSM, hSK, -, -, -, -, hSTT, -, -, -, -, -, hSEta, -, -, hSDel, -⟩ := hS
  unfold Formalism.MainNotions.SizeN Formalism.MainNotions.szTh at hSN
  unfold Formalism.MainNotions.SizeK Formalism.MainNotions.szTh at hSK
  unfold Formalism.MainNotions.SizeTT Formalism.MainNotions.szNst Formalism.MainNotions.szTh at hSTT
  unfold Formalism.MainNotions.SizeEta at hSEta
  unfold Formalism.MainNotions.SizeDel at hSDel
  rw [Real.rpow_one] at f5 f12 f13 f14 f15 f16 f17
  rw [Real.rpow_zero] at f10
  have mono : ∀ u v : ℝ, u ≤ v → L.sc.x ^ u ≤ L.sc.x ^ v := fun u v h => Real.rpow_le_rpow_of_exponent_le hx1.le h
  have nat4 : L.sc.x ^ (4 : ℝ) = L.sc.x ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat3 : L.sc.x ^ (3 : ℝ) = L.sc.x ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat2 : L.sc.x ^ (2 : ℝ) = L.sc.x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat6 : L.sc.x ^ (6 : ℝ) = L.sc.x ^ 6 := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have natA : L.sc.x ^ Scale.A = L.sc.x ^ 26 := by
    unfold Scale.A; rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have natA2 : L.sc.x ^ (Scale.A / 2) = L.sc.x ^ 13 := by
    unfold Scale.A; rw [show (26 / 2 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 := by rw [← nat3]; exact le_trans hSN.2 (mono _ _ (by linarith only [he0, he1]))
  have hn2 : L.sc.x ^ 2 ≤ (D.R.n : ℝ) := by rw [← nat2]; exact le_trans (mono _ _ (by linarith only [he0, he1])) hSN.1
  have hk4 : L.sc.x ^ 4 ≤ (D.R.k : ℝ) := by rw [← nat4]; exact le_trans (mono _ _ (by linarith only [he0, he1])) hSK.1
  rw [nat6] at hk6
  have hn0 : (0 : ℝ) < (D.R.n : ℝ) := lt_of_lt_of_le (by positivity) hn2
  have hxe1 : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow hx1.le he0.le
  have hb : L.sc.b = Real.exp (L.sc.x ^ L.sc.eps) := rfl
  have hb0 : 0 < L.sc.b := by rw [hb]; exact Real.exp_pos _
  have ha : L.sc.a = L.sc.x * L.sc.b := rfl
  have ha0 : 0 < L.sc.a := by rw [ha]; positivity
  have hax : L.sc.a / L.sc.x = L.sc.b := by rw [ha]; field_simp
  have hXd : L.sc.X' = Real.exp (L.sc.x ^ (L.sc.eps / 3)) := rfl
  have hX0 : 0 < L.sc.X' := by rw [hXd]; exact Real.exp_pos _
  have hX1 : 1 ≤ L.sc.X' := by rw [hXd]; exact Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hb'X : L.sc.b' * L.sc.X' = L.sc.x * L.sc.b := by
    unfold Scale.b'; rw [div_mul_cancel₀ _ hX0.ne', ha]
  have hb'0 := sc_b'_nonneg L.sc
  have hXpp : L.sc.X'' D.R.n = L.sc.X' * (L.sc.x * (D.R.n : ℝ)) := by
    unfold Scale.X'' Scale.w'' Scale.b'
    field_simp
  have hlogX : Real.log L.sc.X' = L.sc.x ^ (L.sc.eps / 3) := by rw [hXd, Real.log_exp]

  have hY10 : 10 ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := f3
  have hY0 : 0 < (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := Real.exp_pos _
  have pY : ∀ q : ℝ, ∀ M : ℕ, q ≤ L.sc.x ^ M → M ≤ 14 → q ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    intro q M hq hM
    refine le_trans hq ?_
    rw [← Real.rpow_natCast]
    apply xpow_le_exp _ _ _ hx0
    have : (M : ℝ) ≤ 14 := by exact_mod_cast hM
    exact le_trans (mul_le_mul_of_nonneg_right this hlx0) f1
  have e_eta : L.etaSz ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
    calc L.etaSz ≤ Real.exp (Real.log L.etaSz) := Real.le_exp_log _
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := Real.exp_le_exp.2 hSEta.2.2.1
      _ ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := Real.exp_le_exp.2 (mono _ _ (by linarith only [he0, he1]))
  have hT4 : L.sc.x ^ (L.sc.eps / 4) ≤ (L.sc.x ^ (23 * L.sc.eps / 48)) := mono _ _ (by linarith only [he0, he1])
  have e_Del : (D.s.Del : ℝ) ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) :=
    calc (D.s.Del : ℝ) ≤ Real.exp (Real.log (D.s.Del : ℝ)) := Real.le_exp_log _
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := Real.exp_le_exp.2 hSDel.2.2.1
      _ ≤ _ := Real.exp_le_exp.2 (by linarith only [hT4])
  have hDel0 : (0 : ℝ) ≤ (D.s.Del : ℝ) := by
    have h := L.Sc_eq
    by_contra hneg
    have : (D.R.k : ℝ) * (4 * (D.s.Del : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith only [not_le.1 hneg])
    linarith only [h, this, hSc100]
  have h7 : L.sc.x * L.sc.x ^ 6 ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) := by
    have : L.sc.x * L.sc.x ^ 6 = L.sc.x ^ ((7 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
    rw [this]
    apply xpow_le_exp _ _ _ hx0
    push_cast
    linarith only [f1]
  have hcG0 : 0 ≤ cG L := by unfold cG; linarith only [hSc100]
  have e_c : cG L ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
    calc cG L = (16 * (D.R.k : ℝ)) * (D.s.Del : ℝ) := by unfold cG; rw [L.Sc_eq]; ring
      _ ≤ (L.sc.x * L.sc.x ^ 6) * Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) :=
          mul_le_mul (mul_le_mul hx16 hk6 hk0.le hx0.le) e_Del hDel0 (by positivity)
      _ ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) * Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by rw [← Real.exp_add]; congr 1; ring
  have e_Nm : Nm D ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    have : Nm D ≤ cG L := by unfold Nm cG; linarith only [hNmSc, hSc100]
    exact le_trans this e_c
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have e_xn : L.sc.x * (D.R.n : ℝ) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := pY _ 4 (le_trans (mul_le_mul_of_nonneg_left hn3 hx0.le) (le_of_eq (by ring))) (by norm_num)
  have e_f : (D.R.f : ℝ) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    have hf : (D.R.f : ℝ) = 2 * (D.R.n : ℝ) := by unfold Ranks.f; push_cast; ring
    rw [hf]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [hx16]) hn0.le) e_xn
  have hla : Real.log L.sc.a = Real.log L.sc.x + L.sc.x ^ L.sc.eps := by
    rw [ha, hb, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hxY : L.sc.x ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := pY _ 1 (by rw [pow_one]) (by norm_num)
  have e_la : Real.log L.sc.a ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by rw [hla]; linarith only [hxY, f4, f5, hxe1]
  have hla0 : 0 ≤ Real.log L.sc.a := by rw [hla]; linarith only [hlx0, hxe1]
  have e_la2 : Real.log (2 * L.sc.a) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    rw [Real.log_mul (by norm_num) ha0.ne', hla]
    have := Real.log_two_lt_d9
    linarith only [this, hxY, f4, f5, hxe1]
  have hla20 : 0 ≤ Real.log (2 * L.sc.a) := Real.log_nonneg (by have := sc_one_lt_a L.sc; linarith only [this])
  have e7 : (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) ^ 7 * L.sc.X' ≤ L.sc.b := by
    rw [hb, hXd, ← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    linarith only [f6, f7, hxe1]
  have hz1 : 1 ≤ L.sc.x ^ (L.sc.eps / 3) := Real.one_le_rpow hx1.le (by positivity)
  have hzz : L.sc.x ^ (L.sc.eps / 3) * (1 + L.sc.x ^ (L.sc.eps / 3)) ≤ 2 * L.sc.x ^ (2 * L.sc.eps / 3) := by
    have : L.sc.x ^ (2 * L.sc.eps / 3) = L.sc.x ^ (L.sc.eps / 3) * L.sc.x ^ (L.sc.eps / 3) := by rw [← Real.rpow_add hx0]; congr 1; ring
    rw [this]
    exact zz_arith _ hz1
  have hzx : L.sc.x ^ (2 * L.sc.eps / 3) ≤ L.sc.x := by
    have := mono (2 * L.sc.eps / 3) 1 (by linarith only [he0, he1])
    rwa [Real.rpow_one] at this
  have hl4 : Real.log 4 ≤ 1387 / 1000 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9
    linarith only [this, h]
  have hl40 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hx120, ?_, ?_⟩
  ·
    refine le_trans ?_ hSTT.1
    have h1 : L.sc.x ^ (-(L.sc.eps / 100)) * L.sc.x ^ (2 + 8 * L.sc.eps - L.sc.eps / 100) * L.sc.delta1 ≤
        L.sc.x ^ (-(L.sc.eps / 100)) * (D.R.n : ℝ) * L.sc.delta1 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSN.1 (Real.rpow_nonneg hx0.le _))
        (sc_delta1_pos L.sc).le
    refine le_trans ?_ h1
    unfold Scale.delta1
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    exact Real.one_le_rpow hx1.le (by linarith only [he0, he1])
  ·
    rw [hax, hXpp]
    unfold c1
    exact first_bound_arith C (cG L) L.etaSz _ _ _ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) _ hC hcG0 L.etaSz_pos.le hla20 (by positivity) f2 e_c e_eta e_la2 e_xn
      hX1 hY10 e7
  ·
    rw [hax, hXpp]
    unfold cfl
    exact n1'_arith C _ (Nm D) _ _ _ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) _ hC (Nat.cast_nonneg _) hNm0 hla0 (by positivity) f2 e_f e_Nm e_la e_xn
      hX1 hY10 e7
  ·
    rw [hax]
    unfold c2 Scale.p0
    rw [natA, rG_rE]
    have hW1 : (1 : ℝ) ≤ L.sc.x ^ 26 := one_le_pow₀ hx1.le
    have hW2 : L.sc.x ^ 2 ≤ L.sc.x ^ 26 := pow_le_pow_right₀ hx1.le (by norm_num)
    have hX40 : (D.R.k : ℝ) ^ 2 * L.sc.x ^ 26 * L.sc.x * L.sc.x ≤ L.sc.X' := by
      have h1 : (D.R.k : ℝ) ^ 2 ≤ (L.sc.x ^ 6) ^ 2 := pow_le_pow_left₀ hk0.le hk6 2
      have h2 : (D.R.k : ℝ) ^ 2 * L.sc.x ^ 26 * L.sc.x * L.sc.x ≤ (L.sc.x ^ 6) ^ 2 * L.sc.x ^ 26 * L.sc.x * L.sc.x :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (pow_pos hx0 26).le) hx0.le) hx0.le
      have h3 : (L.sc.x ^ 6) ^ 2 * L.sc.x ^ 26 * L.sc.x * L.sc.x = L.sc.x ^ ((40 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
      rw [h3] at h2
      refine le_trans h2 ?_
      rw [hXd]
      apply xpow_le_exp _ _ _ hx0
      push_cast
      exact f11
    have t1 := second_bound_arith_a (Real.log 4 * C * (rE L.sc.eps : ℝ) * Real.log L.sc.x) (D.R.k : ℝ) (L.sc.x ^ 26) L.sc.x L.sc.b' L.sc.X' L.sc.b
      (by linarith only [f12]) hx0 (by positivity) hb'0 hX40 hb'X
    have t2 := second_bound_arith_b (Real.log 4 * C * Real.log L.sc.x) (D.R.k : ℝ) (L.sc.x ^ 26) L.sc.x L.sc.b
      (by linarith only [f13]) hx0 hk1 hW2 hW1 hb0.le
    rw [ha]
    have e0 : Real.log 4 * ((D.R.k : ℝ) ^ 2 * L.sc.x ^ 26) * (C * (rE L.sc.eps : ℝ) * L.sc.b' * Real.log L.sc.x +
        C * Real.log L.sc.x * (L.sc.x * L.sc.b * (((D.R.k : ℝ) * L.sc.x ^ 26) ^ 4)⁻¹)) =
        Real.log 4 * C * (rE L.sc.eps : ℝ) * Real.log L.sc.x * ((D.R.k : ℝ) ^ 2 * L.sc.x ^ 26) * L.sc.b' +
        Real.log 4 * C * Real.log L.sc.x * ((D.R.k : ℝ) ^ 2 * L.sc.x ^ 26) *
          (L.sc.x * L.sc.b * (((D.R.k : ℝ) * L.sc.x ^ 26) ^ 4)⁻¹) := by ring
    rw [e0]
    exact le_trans (add_le_add t1 t2) (le_of_eq (by ring))
  ·
    rw [hax]
    unfold c3
    have hbo : L.sc.b ^ (L.sc.x ^ (-(L.sc.eps / 2))) = Real.exp (L.sc.x ^ (L.sc.eps / 2)) := by
      rw [hb, ← Real.exp_mul, ← Real.rpow_add hx0]
      congr 2
      ring
    rw [hbo]
    have h3e : (40 : ℝ) ≤ Real.exp 4 := forty_le_exp_four
    have u0 : L.sc.X' * (L.sc.b' / L.sc.x) = L.sc.b := by
      have : L.sc.X' * (L.sc.b' / L.sc.x) = (L.sc.b' * L.sc.X') / L.sc.x := by ring
      rw [this, hb'X]; field_simp
    have u1 : 40 * (L.sc.X' * L.etaSz) ≤ L.sc.b := by
      have hη : L.etaSz ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) :=
        le_trans (Real.le_exp_log _) (Real.exp_le_exp.2 hSEta.2.2.1)
      calc 40 * (L.sc.X' * L.etaSz) ≤ Real.exp 4 * (Real.exp (L.sc.x ^ (L.sc.eps / 3)) * Real.exp (L.sc.x ^ (L.sc.eps / 4))) := by
            rw [hXd]
            exact mul_le_mul h3e (mul_le_mul_of_nonneg_left hη (Real.exp_pos _).le)
              (mul_nonneg (Real.exp_pos _).le L.etaSz_pos.le) (Real.exp_pos _).le
        _ = Real.exp (4 + (L.sc.x ^ (L.sc.eps / 3) + L.sc.x ^ (L.sc.eps / 4))) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ L.sc.b := by rw [hb]; exact Real.exp_le_exp.2 (by linarith only [f7, f8, f10])
    have u2 : 40 * (L.sc.X' * Real.exp (L.sc.x ^ (L.sc.eps / 2))) ≤ L.sc.b := by
      calc 40 * (L.sc.X' * Real.exp (L.sc.x ^ (L.sc.eps / 2))) ≤
            Real.exp 4 * (Real.exp (L.sc.x ^ (L.sc.eps / 3)) * Real.exp (L.sc.x ^ (L.sc.eps / 2))) := by
            rw [hXd]
            exact mul_le_mul_of_nonneg_right h3e (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        _ = Real.exp (4 + (L.sc.x ^ (L.sc.eps / 3) + L.sc.x ^ (L.sc.eps / 2))) := by rw [Real.exp_add, Real.exp_add]
        _ ≤ L.sc.b := by rw [hb]; exact Real.exp_le_exp.2 (by linarith only [f7, f9, f10])
    have u3 : 40 * (L.sc.X' * (C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1)) ≤ L.sc.b := by
      have hd : 1 / L.sc.delta1 = L.sc.x ^ (L.sc.eps / 8) := by
        unfold Scale.delta1
        rw [Real.rpow_neg hx0.le, one_div, inv_inv]
      have hXw : L.sc.X' * L.sc.w'' D.R.n = L.sc.b / (D.R.n : ℝ) := by
        unfold Scale.w''
        have : L.sc.X' * (L.sc.b' / (L.sc.x * (D.R.n : ℝ))) = (L.sc.b' * L.sc.X') / (L.sc.x * (D.R.n : ℝ)) := by ring
        rw [this, hb'X]; field_simp
      have h8 : L.sc.x ^ (L.sc.eps / 8) ≤ L.sc.x := by
        have := mono (L.sc.eps / 8) 1 (by linarith only [he0, he1])
        rwa [Real.rpow_one] at this
      have h80 : 0 ≤ L.sc.x ^ (L.sc.eps / 8) := Real.rpow_nonneg hx0.le _
      have e1 : 40 * (L.sc.X' * (C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1)) =
          (40 * C * Real.log L.sc.x * (1 / L.sc.delta1)) * (L.sc.X' * L.sc.w'' D.R.n) := by ring
      rw [e1, hd, hXw]
      have h1 : 40 * C * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8) ≤ (D.R.n : ℝ) := by
        calc 40 * C * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8) ≤ L.sc.x * L.sc.x := mul_le_mul f14 h8 h80 hx0.le
          _ = L.sc.x ^ 2 := by ring
          _ ≤ _ := hn2
      calc 40 * C * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8) * (L.sc.b / (D.R.n : ℝ)) ≤ (D.R.n : ℝ) * (L.sc.b / (D.R.n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = L.sc.b := by field_simp
    have e2 : Real.log 4 * L.sc.X' * (L.sc.b' / L.sc.x + L.etaSz + C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1 +
        Real.exp (L.sc.x ^ (L.sc.eps / 2))) = Real.log 4 * (L.sc.X' * (L.sc.b' / L.sc.x) + L.sc.X' * L.etaSz +
          L.sc.X' * (C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) + L.sc.X' * Real.exp (L.sc.x ^ (L.sc.eps / 2))) := by ring
    rw [e2, u0]
    have h2b : L.sc.b + L.sc.X' * L.etaSz + L.sc.X' * (C * L.sc.w'' D.R.n * Real.log L.sc.x / L.sc.delta1) +
        L.sc.X' * Real.exp (L.sc.x ^ (L.sc.eps / 2)) ≤ 43 / 40 * L.sc.b := by linarith only [u1, u2, u3]
    calc _ ≤ Real.log 4 * (43 / 40 * L.sc.b) := mul_le_mul_of_nonneg_left h2b hl40
      _ ≤ 1387 / 1000 * (43 / 40 * L.sc.b) := mul_le_mul_of_nonneg_right hl4 (by positivity)
      _ ≤ 3 / 2 * L.sc.b := by linarith only [hb0]
  ·
    rw [hlogX]
    unfold c4
    have hLa0 : 0 ≤ La K L.sc := by
      unfold La; exact mul_nonneg (mul_nonneg hK.1 (by positivity)) hla0
    have hLa1 : La K L.sc ≤ L.sc.x := by
      have := mono (L.sc.eps + L.sc.eps / 48) 1 (by linarith only [he0, he1])
      rw [Real.rpow_one] at this
      exact le_trans h5.2.1 this
    have hp0 : L.sc.x ^ 3 ≤ L.sc.p0 D.R.k := by
      unfold Scale.p0
      rw [natA]
      have h1 : L.sc.x ^ 3 ≤ L.sc.x ^ 26 := pow_le_pow_right₀ hx1.le (by norm_num)
      have h2 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 2 := one_le_pow₀ hk1
      calc L.sc.x ^ 3 ≤ 1 * L.sc.x ^ 26 := by rw [one_mul]; exact h1
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (pow_pos hx0 26).le
    exact fourth_bound_arith _ C _ _ _ _ _ L.sc.x hC hlx0 hLa0 ha0.le hx0 hk0 (by linarith only [hzz, hzx]) f15
      (le_trans (mul_le_mul_of_nonneg_right hLa1 (pow_pos hx0 3).le) (le_trans (le_of_eq (by ring)) hk4)) hp0
  ·
    have h2 : L.sc.x ^ (-2 + L.sc.eps) = L.sc.x ^ L.sc.eps * (L.sc.x ^ 2)⁻¹ := by
      rw [add_comm, Real.rpow_add hx0, Real.rpow_neg hx0.le, nat2]
    rw [h2]
    have h3 : L.sc.x ^ L.sc.eps ≤ L.sc.x / 120 := by linarith only [f16]
    calc L.sc.x ^ L.sc.eps * (L.sc.x ^ 2)⁻¹ ≤ L.sc.x / 120 * (L.sc.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 1 / L.sc.x / 120 := by field_simp
  ·
    have hw0 := sc_w''_nonneg L.sc D.R.n
    obtain ⟨hw1, hw2⟩ := w''_le L.sc D.R.n (Nat.cast_pos.1 hn0)
    have hab := two_b'_le_a L.sc
    have hwpos : 0 < L.sc.w'' D.R.n := by
      unfold Scale.w'' Scale.b'; positivity
    have hXw : L.sc.X'' D.R.n * L.sc.w'' D.R.n = L.sc.a := by
      unfold Scale.X''; exact div_mul_cancel₀ _ hwpos.ne'
    have hq : 480 * L.sc.x ^ 2 ≤ (D.R.k : ℝ) * L.sc.x ^ 13 := by
      have h0 : 480 ≤ L.sc.x * L.sc.x := le_trans (by norm_num) (mul_le_mul hx120 hx120 (by norm_num) hx0.le)
      have h1 : 480 * L.sc.x ^ 2 ≤ (L.sc.x * L.sc.x) * L.sc.x ^ 2 := mul_le_mul_of_nonneg_right h0 (by positivity)
      have h2 : (L.sc.x * L.sc.x) * L.sc.x ^ 2 = L.sc.x ^ 4 := by ring
      have h3 : L.sc.x ^ 4 ≤ L.sc.x ^ 13 := pow_le_pow_right₀ hx1.le (by norm_num)
      calc 480 * L.sc.x ^ 2 ≤ L.sc.x ^ 4 := by rw [← h2]; exact h1
        _ ≤ 1 * L.sc.x ^ 13 := by rw [one_mul]; exact h3
        _ ≤ _ := mul_le_mul_of_nonneg_right hk1 (pow_pos hx0 13).le
    have hq1 : 1 ≤ (D.R.k : ℝ) * L.sc.x ^ 13 := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hx1.le)
    have hθ : thW D L.sc = 1 / ((D.R.k : ℝ) * L.sc.x ^ 13) := by unfold thW; rw [natA2]
    have hlg : Real.log (2 * L.sc.X'' D.R.n) ≤ 2 * L.sc.x := by
      rw [hXpp, show 2 * (L.sc.X' * (L.sc.x * (D.R.n : ℝ))) = L.sc.X' * (2 * (L.sc.x * (D.R.n : ℝ))) by ring,
        Real.log_mul hX0.ne' (by positivity), hlogX]
      have h1 : 2 * (L.sc.x * (D.R.n : ℝ)) ≤ L.sc.x ^ ((5 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have h0 := mul_le_mul_of_nonneg_left hn3 hx0.le
        calc 2 * (L.sc.x * (D.R.n : ℝ)) ≤ L.sc.x * (L.sc.x * L.sc.x ^ 3) :=
              mul_le_mul (by linarith only [hx16]) h0 (by positivity) hx0.le
          _ = L.sc.x ^ 5 := by ring
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_rpow hx0] at h2
      push_cast at h2
      have h3 : L.sc.x ^ (L.sc.eps / 3) ≤ L.sc.x := by
        have := mono (L.sc.eps / 3) 1 (by linarith only [he0, he1])
        rwa [Real.rpow_one] at this
      linarith only [h2, h3, f17]
    have hlg0 : 0 ≤ Real.log (2 * L.sc.X'' D.R.n) := by
      apply Real.log_nonneg
      rw [hXpp]
      have hn1 : (1 : ℝ) ≤ (D.R.n : ℝ) := le_trans (one_le_pow₀ hx1.le) hn2
      have := one_le_mul_of_one_le_of_one_le hX1 (one_le_mul_of_one_le_of_one_le hx1.le hn1)
      linarith only [this]
    obtain ⟨hSc1, hSc2⟩ := Sc_facts P
    have hXpp1 : 1 ≤ L.sc.X'' D.R.n := by
      rw [hXpp]
      have hn1 : (1 : ℝ) ≤ (D.R.n : ℝ) := le_trans (one_le_pow₀ hx1.le) hn2
      exact one_le_mul_of_one_le_of_one_le hX1 (one_le_mul_of_one_le_of_one_le hx1.le hn1)
    have h2xY : 2 * L.sc.x ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
      pY _ 2 (by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [hx16]) hx0.le) (by norm_num)
    rw [hax]
    unfold thS
    exact ninth_bound_arith_b _ _ _ _ L.sc.a L.sc.x L.Sc (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) L.sc.X' L.sc.b hXw ha
      (by rw [hθ]; positivity) (by rw [hθ, div_le_one (by linarith only [hq1])]; exact hq1) hlg0 hlg (le_trans hlg h2xY)
      (by linarith only [hSc1, hSc2]) (by linarith only [hw1, hw2, hab, hb'0]) hx0
      (by rw [hθ, mul_one_div, div_le_one (by linarith only [hq1])]; exact hq) (by linarith only [hSc1])
      (by unfold cG at e_c; linarith only [e_c, hSc1]) hY10 hXpp1
      (by rw [hXpp]; exact mul_le_mul_of_nonneg_left e_xn hX0.le) hX0.le e7
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
