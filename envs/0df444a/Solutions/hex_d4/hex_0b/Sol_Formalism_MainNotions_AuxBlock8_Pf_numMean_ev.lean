-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.numMean_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:08:26.813568+00:00
-- url     : https://prove2.me/submissions/3823dbdd-0679-4325-8507-d342ca3a565e

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_c8.hex_f9.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_log
import Theorems.hex_69.hex_cc.Thm_Formalism_MainNotions_AuxBlock8_Pf_ev_pow
import Theorems.hex_66.hex_d0.Thm_Formalism_MainNotions_AuxBlock8_Pf_rG_rE
import Theorems.hex_cf.hex_f6.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_xpow
import Theorems.hex_9c.hex_64.Thm_Formalism_MainNotions_AuxBlock8_Pf_Gp_le
import Theorems.hex_57.hex_56.Thm_Formalism_MainNotions_AuxBlock8_Pf_first_count_le_log
import Theorems.hex_07.hex_de.Thm_Formalism_MainNotions_AuxBlock8_Pf_tot_arith
import Theorems.hex_08.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_k_le_x_pow_six
import Theorems.hex_de.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_k
import Theorems.hex_96.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_xpow_le_exp
import Theorems.hex_39.hex_2d.Thm_Formalism_MainNotions_AuxBlock8_Pf_second_level_lt_good_of_log
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91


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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (eps : ℝ) (K : Consts) (hK : K.Nonneg) (Cm : ℝ) (hCm : 0 ≤ Cm) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      adm5 D L K (eps / 48) → NumMean D L K Cm := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have F1 := ev_pow (K.kII * (rE eps : ℝ) ^ 2) ((9 / 2 + 10 * eps + eps / 100) + -26) (-12) (by linarith)
  have F2 := ev_log (Cm * cNE eps) 1 one_pos
  have F3 := ev_log 514 (eps / 8) (by positivity)
  have F4 := ev_log (3 * cGE eps) (eps / 8) (by positivity)
  have F5 := ev_log 18 eps he0
  have F6 := ev_log 10 eps he0
  have F6' := ev_pow 2 (eps / 3) eps (by linarith)
  have F7 := ev_pow 48 (eps + eps / 100 + 1 / 2 + (2 + 8 * eps + eps / 100) + -12 + eps / 3 + eps / 3) (-9)
    (by linarith)
  filter_upwards [F1, F2, F3, F4, F5, F6, F6', F7, eventually_ge_atTop (Real.exp 1)] with
    x f1 f2 f3 f4 f5 f6 f6' f7 hxe D L hx heps hS h5
  subst hx
  subst heps
  have hx0 := sc_x_pos L.sc
  have hx1 := L.sc.one_lt_alt
  have lx1 : 1 ≤ Real.log L.sc.x := (Real.le_log_iff_exp_le hx0).2 hxe
  have hk1 := one_le_k D
  have hk6 := k_le_x_pow_six L hS
  have hkII : 0 ≤ K.kII := hK.2.2.1
  have hA13 : Scale.A / 2 = 13 := by unfold Scale.A; norm_num
  have hd1 : L.sc.delta1 ≤ 1 := by
    unfold Scale.delta1
    exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (by linarith)
  have hd0 := sc_delta1_pos L.sc
  have hL2 := second_level_lt_good_of_log L hS hxe f3
  obtain ⟨hSN, hSM, hSK, -, -, -, -, hSTT, -⟩ := hS
  unfold Formalism.MainNotions.SizeN Formalism.MainNotions.szTh at hSN
  unfold Formalism.MainNotions.SizeM Formalism.MainNotions.szTh at hSM
  unfold Formalism.MainNotions.SizeK Formalism.MainNotions.szTh at hSK
  unfold Formalism.MainNotions.SizeTT Formalism.MainNotions.szNst Formalism.MainNotions.szTh at hSTT
  have hb'k : (D.R.k : ℝ) ≤ L.sc.b' := by
    have h1 : L.sc.x ^ (5 : ℝ) ≤ Real.exp (L.sc.x ^ L.sc.eps - L.sc.x ^ (L.sc.eps / 3)) :=
      xpow_le_exp _ _ _ hx0 (by linarith)
    have h2 : L.sc.b' = L.sc.x * Real.exp (L.sc.x ^ L.sc.eps - L.sc.x ^ (L.sc.eps / 3)) := by
      unfold Scale.b' Scale.a Scale.b Scale.X' Scale.L
      rw [Real.exp_sub]; ring
    have h3 : L.sc.x ^ (6 : ℝ) = L.sc.x * L.sc.x ^ (5 : ℝ) := by
      rw [show (6 : ℝ) = 1 + 5 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    rw [h2]
    calc (D.R.k : ℝ) ≤ L.sc.x * L.sc.x ^ (5 : ℝ) := h3 ▸ hk6
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hx0.le
  refine ⟨?_, ?_, hL2, ?_, ?_, ?_, ?_⟩
  ·
    rw [rG_rE]
    have hA : -Scale.A = -26 := by unfold Scale.A; rfl
    rw [hA]
    have h26 : 0 ≤ L.sc.x ^ (-26 : ℝ) := Real.rpow_nonneg hx0.le _
    calc K.kII * (rE L.sc.eps : ℝ) ^ 2 * (D.R.k : ℝ) * L.sc.x ^ (-26 : ℝ)
        ≤ K.kII * (rE L.sc.eps : ℝ) ^ 2 * L.sc.x ^ (9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) * L.sc.x ^ (-26 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSK.2 (by positivity)) h26
      _ = K.kII * (rE L.sc.eps : ℝ) ^ 2 * L.sc.x ^ ((9 / 2 + 10 * L.sc.eps + L.sc.eps / 100) + -26) := by
          rw [mul_assoc, ← Real.rpow_add hx0]
      _ ≤ _ := f1
  ·
    rw [hA13, show (-12 : ℝ) = 1 - 13 by norm_num, Real.rpow_sub hx0]
    apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hx0.le _)
    calc Cm * (N1 L.sc : ℝ) ≤ Cm * (cNE L.sc.eps * Real.log L.sc.x) :=
          mul_le_mul_of_nonneg_left (first_count_le_log L.sc hxe) hCm
      _ = Cm * cNE L.sc.eps * Real.log L.sc.x := by ring
      _ ≤ _ := f2
  ·
    have h8 : 0 ≤ L.sc.x ^ (L.sc.eps / 8) := Real.rpow_nonneg hx0.le _
    calc 3 * (Gp L.sc : ℝ) ≤ 3 * (cGE L.sc.eps * Real.log L.sc.x * L.sc.x ^ (L.sc.eps / 8)) :=
          mul_le_mul_of_nonneg_left (Gp_le L.sc hxe) (by norm_num)
      _ = (3 * cGE L.sc.eps * Real.log L.sc.x) * L.sc.x ^ (L.sc.eps / 8) := by ring
      _ ≤ L.sc.x ^ (L.sc.eps / 8) * L.sc.x ^ (L.sc.eps / 8) := mul_le_mul_of_nonneg_right f4 h8
      _ = L.sc.x ^ (L.sc.eps / 4) := by rw [← Real.rpow_add hx0]; congr 1; ring
  ·
    rw [hA13]
    have h13 : 0 < L.sc.x ^ (13 : ℝ) := Real.rpow_pos_of_pos hx0 _
    rw [one_le_div (by positivity)]
    have h1 : L.sc.x ^ (18 : ℝ) ≤ Real.exp (L.sc.x ^ L.sc.eps) := xpow_le_exp _ _ _ hx0 f5
    calc (D.R.k : ℝ) * L.sc.x ^ (13 : ℝ) ≤ L.sc.x ^ (6 : ℝ) * L.sc.x ^ (13 : ℝ) :=
          mul_le_mul_of_nonneg_right hk6 h13.le
      _ = L.sc.x * L.sc.x ^ (18 : ℝ) := by
          rw [← Real.rpow_add hx0, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
      _ ≤ L.sc.x * Real.exp (L.sc.x ^ L.sc.eps) := mul_le_mul_of_nonneg_left h1 hx0.le
      _ = L.sc.a := rfl
  ·
    rw [one_le_div (by linarith)]
    have hNs : 1 ≤ Nstar D L.sc := by
      unfold Nstar
      have h1 : L.sc.x ^ (2 + 8 * L.sc.eps - L.sc.eps / 100) * L.sc.delta1 ≤ (D.R.n : ℝ) * L.sc.delta1 :=
        mul_le_mul_of_nonneg_right hSN.1 hd0.le
      have h2 : 1 ≤ L.sc.x ^ (2 + 8 * L.sc.eps - L.sc.eps / 100) * L.sc.delta1 := by
        unfold Scale.delta1
        rw [← Real.rpow_add hx0]
        exact one_le_xpow L.sc _ (by linarith)
      nlinarith
    have hxe1 : 1 ≤ L.sc.x ^ L.sc.eps := one_le_xpow L.sc _ he0.le
    have hLa : 1 ≤ La K L.sc := le_trans (one_le_xpow L.sc _ (by linarith)) h5.1
    have hb0 : 0 ≤ L.sc.b' := sc_b'_nonneg L.sc
    have h3 : 1 ≤ Nstar D L.sc * L.sc.x ^ L.sc.eps * La K L.sc := by
      have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hNs hxe1) hLa
      exact this
    calc (D.R.k : ℝ) ≤ 1 * L.sc.b' := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hb0
  ·
    have e2 : (D.R.m : ℝ) ≤ L.sc.x ^ (L.sc.eps / 100) * L.sc.x ^ (1 / 2 : ℝ) := by
      refine le_trans hSM.2 (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hx0.le _))
      rw [← Real.sqrt_eq_rpow]
      apply Real.sqrt_le_sqrt
      nlinarith
    have e3 : (D.host.TT.card : ℝ) ≤ 2 * L.sc.x ^ (2 + 8 * L.sc.eps + L.sc.eps / 100) := by
      have hn0 : (0 : ℝ) ≤ (D.R.n : ℝ) := Nat.cast_nonneg _
      have : 2 * (D.R.n : ℝ) * L.sc.delta1 ≤ 2 * (D.R.n : ℝ) := by nlinarith
      linarith [hSTT.2, hSN.2]
    exact tot_arith _ _ _ _ hx1 he0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) e2 e3 f7
end Formalism.MainNotions.AuxBlock8.Pf
