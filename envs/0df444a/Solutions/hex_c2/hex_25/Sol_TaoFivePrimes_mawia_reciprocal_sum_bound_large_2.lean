-- Prove2me | solution 2 for TaoFivePrimes.mawia_reciprocal_sum_bound_large
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T08:20:38.623389+00:00
-- url     : https://prove2.me/submissions/1f8ad9de-78a2-4a6c-b246-8de2fb535c20

import Mathlib
import Definitions.hex_6e.hex_58.Def_DusartTable1ZeroRanges_433_20261018
import Theorems.hex_42.hex_cf.Thm_TaoFivePrimes_reciprocal_primes_theta_tail_identity
import Theorems.hex_13.hex_0b.Thm_TaoFivePrimes_schoenfeld_psi_error_to_exp23
import Theorems.hex_22.hex_51.Thm_TaoFivePrimes_rosser_schoenfeld_psi_le
import Theorems.hex_c6.hex_d6.Thm_OAI_riemannZeta_ne_zero_of_seven_eighths_lt_re
import Theorems.hex_af.hex_49.Thm_ExplicitPNT_DusartTable1_Modules_LowZeroReciprocal
import Theorems.hex_4c.hex_0c.Thm_ExplicitPNT_DusartTable1_Modules_PowerQuarterWeights
import Theorems.hex_1e.hex_60.Thm_ExplicitPNT_DusartTable1_Modules_ShiftedLogarithmicTail
import Theorems.hex_d7.hex_52.Thm_zeta_ne_zero_of_mem_strip_of_abs_im_le_two
import Theorems.hex_ac.hex_5b.Thm_TaoFivePrimes_zeta_ne_zero_strip_im_two_to_fourteen
import Theorems.hex_4a.hex_25.Thm_TaoFivePrimes_rh_verified_block_14_1e2
import Theorems.hex_1d.hex_d5.Thm_TaoFivePrimes_rh_verified_block_1e2_1e3
import Theorems.hex_4e.hex_6d.Thm_TaoFivePrimes_rh_verified_block_1e3_1e4
import Theorems.hex_d6.hex_aa.Thm_TaoFivePrimes_rh_verified_block_1e4_1e5

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace MawiaReciprocalSumLargeProof

open Complex Real Set Filter Topology MeasureTheory DusartSmoothing

/-! ### Step 1: Elementary numerical exponential/logarithm bounds -/

private lemma exp_one_gt_271828 : (2.718281828 : ℝ) < Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

private lemma exp_one_lt_271829 : Real.exp 1 < (2.718281829 : ℝ) := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_nat_ge (n : ℕ) : (2.718281828 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
  have h1 : (2.718281828 : ℝ) ≤ Real.exp 1 := exp_one_gt_271828.le
  calc (2.718281828 : ℝ) ^ n ≤ (Real.exp 1) ^ n := by gcongr
    _ = Real.exp ((n : ℝ) * 1) := (Real.exp_nat_mul 1 n).symm
    _ = Real.exp (n : ℝ) := by rw [mul_one]

private lemma exp_nat_le (n : ℕ) : Real.exp (n : ℝ) ≤ (2.718281829 : ℝ) ^ n := by
  have h1 : Real.exp 1 ≤ (2.718281829 : ℝ) := exp_one_lt_271829.le
  calc Real.exp (n : ℝ) = Real.exp ((n : ℝ) * 1) := by rw [mul_one]
    _ = (Real.exp 1) ^ n := Real.exp_nat_mul 1 n
    _ ≤ (2.718281829 : ℝ) ^ n := by gcongr

private lemma log_100000_div_two_pi_le : Real.log (100000 / (2 * Real.pi)) ≤ 39 / 4 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpos : (0 : ℝ) < 100000 / (2 * Real.pi) := by positivity
  have h4 : (100000 / (2 * Real.pi)) ^ 4 ≤ Real.exp (39 : ℝ) := by
    have hstep : 100000 / (2 * Real.pi) ≤ 100000 / (2 * (3.1415 : ℝ)) := by gcongr
    calc (100000 / (2 * Real.pi)) ^ 4
        ≤ (100000 / (2 * (3.1415 : ℝ))) ^ 4 := by gcongr
      _ ≤ (2.718281828 : ℝ) ^ 39 := by norm_num
      _ ≤ Real.exp ((39 : ℕ) : ℝ) := exp_nat_ge 39
      _ = Real.exp 39 := by norm_num
  have hlog := Real.log_le_log (pow_pos hpos 4) h4
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_14_le : Real.log 14 ≤ 8 / 3 := by
  have h3 : (14 : ℝ) ^ 3 ≤ Real.exp (8 : ℝ) := by
    calc (14 : ℝ) ^ 3 ≤ (2.718281828 : ℝ) ^ 8 := by norm_num
      _ ≤ Real.exp ((8 : ℕ) : ℝ) := exp_nat_ge 8
      _ = Real.exp 8 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (14 : ℝ) ^ 3) h3
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma log_100000_le : Real.log 100000 ≤ 12 := by
  have h : (100000 : ℝ) ≤ Real.exp (12 : ℝ) := by
    calc (100000 : ℝ) ≤ (2.718281828 : ℝ) ^ 12 := by norm_num
      _ ≤ Real.exp ((12 : ℕ) : ℝ) := exp_nat_ge 12
      _ = Real.exp 12 := by norm_num
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 100000) h
  rwa [Real.log_exp] at hlog

private lemma exp_18_lt_1e8 : Real.exp 18 < (10 : ℝ) ^ 8 := by
  calc Real.exp (18 : ℝ) = Real.exp ((18 : ℕ) : ℝ) := by norm_num
    _ ≤ (2.718281829 : ℝ) ^ 18 := exp_nat_le 18
    _ < (10 : ℝ) ^ 8 := by norm_num

private lemma log_gt_18 {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) : (18 : ℝ) < Real.log x := by
  have h : Real.exp 18 < x := lt_of_lt_of_le exp_18_lt_1e8 hx
  have hlog := Real.log_lt_log (Real.exp_pos 18) h
  rwa [Real.log_exp] at hlog

/-! ### Step 2: RH up to height 100,000 and Re(ρ) ≤ 7/8 -/

private lemma rh_up_to_1e5_nonneg (s : ℂ) (hs : riemannZeta s = 0)
    (h0 : 0 < s.re) (h1 : s.re < 1) (ha : 0 ≤ s.im) (hb : s.im ≤ 100000) :
    s.re = 1 / 2 := by
  by_cases h2 : s.im ≤ 2
  · exfalso
    exact zeta_ne_zero_of_mem_strip_of_abs_im_le_two s h0 h1
      (by rw [abs_of_nonneg ha]; exact h2) hs
  push Not at h2
  by_cases h14 : s.im ≤ 14
  · exfalso
    exact TaoFivePrimes.zeta_ne_zero_strip_im_two_to_fourteen s h0 h1 h2.le h14 hs
  push Not at h14
  by_cases h100 : s.im ≤ 10 ^ 2
  · exact TaoFivePrimes.rh_verified_block_14_1e2 s hs h0 h1 h14.le h100
  push Not at h100
  by_cases h1000 : s.im ≤ 10 ^ 3
  · exact TaoFivePrimes.rh_verified_block_1e2_1e3 s hs h0 h1 h100.le h1000
  push Not at h1000
  by_cases h10000 : s.im ≤ 10 ^ 4
  · exact TaoFivePrimes.rh_verified_block_1e3_1e4 s hs h0 h1 h1000.le h10000
  push Not at h10000
  exact TaoFivePrimes.rh_verified_block_1e4_1e5 s hs h0 h1 h10000.le (by norm_num; linarith)

private lemma rh_up_to_1e5_abs (ρ : ℂ) (hρ : RvM.IsNontrivialZero ρ)
    (hγ : |ρ.im| ≤ 100000) : ρ.re = 1 / 2 := by
  by_cases him : 0 ≤ ρ.im
  · exact rh_up_to_1e5_nonneg ρ hρ.1 hρ.2.1 hρ.2.2 him (by rwa [abs_of_nonneg him] at hγ)
  · push Not at him
    let ρ' : ℂ := starRingEnd ℂ ρ
    have hzero' : riemannZeta ρ' = 0 := by
      dsimp [ρ']
      rw [riemannZeta_conj, hρ.1, map_zero]
    have hre' : ρ'.re = ρ.re := by simp [ρ']
    have him' : ρ'.im = -ρ.im := by simp [ρ']
    have h := rh_up_to_1e5_nonneg ρ' hzero' (by rw [hre']; exact hρ.2.1)
      (by rw [hre']; exact hρ.2.2) (by linarith) (by rw [abs_of_neg him] at hγ; linarith)
    rwa [hre'] at h

private lemma re_le_seven_eighths (ρ : ℂ) (hρ : RvM.IsNontrivialZero ρ) :
    ρ.re ≤ 7 / 8 := by
  by_contra h
  push Not at h
  exact OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re h hρ.1

private lemma abs_im_pos_of_nontrivial (ρ : ℂ) (hρ : RvM.IsNontrivialZero ρ) :
    0 < |ρ.im| := by
  by_contra h
  push Not at h
  exact zeta_ne_zero_of_mem_strip_of_abs_im_le_two ρ hρ.2.1 hρ.2.2 (by linarith) hρ.1

/-! ### Step 3: Finite-sum zero bounds (low and high) and smoothed explicit formula -/

private noncomputable def Wlow (t : ℝ) : ℝ := if t ≤ 100000 then 1 / t else 0
private noncomputable def Whigh (t : ℝ) : ℝ := if 100000 < t then 1 / t ^ 3 else 0

private lemma low_zero_sum_le_32 (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, RvM.IsNontrivialZero ρ) :
    (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Wlow |ρ.im|) ≤ 32 := by
  have hpos : ∀ Zp : Finset ℂ,
      (∀ ρ ∈ Zp, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im) →
      (∑ ρ ∈ Zp, (RvM.zeroMult ρ : ℝ) * Wlow ρ.im) ≤ 16 := by
    intro Zp hZp
    classical
    let Zf := Zp.filter (fun ρ : ℂ => ρ.im ≤ 100000)
    have heq : (∑ ρ ∈ Zp, (RvM.zeroMult ρ : ℝ) * Wlow ρ.im) =
        ∑ ρ ∈ Zf, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : ρ.im ≤ 100000 <;> simp [Wlow, h]
    rw [heq]
    have hbound := ExplicitPNT.DusartTable1.Modules.LowZeroReciprocal Zf
      (fun ρ hρ => hZp ρ (Finset.mem_filter.mp hρ).1) 100000 (by norm_num)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog1 : Real.log (100000 / (2 * Real.pi)) ≤ 39 / 4 := log_100000_div_two_pi_le
    have hlog1_nonneg : 0 ≤ Real.log (100000 / (2 * Real.pi)) := by
      apply Real.log_nonneg
      have hpi2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hlog14 : Real.log 14 ≤ 8 / 3 := log_14_le
    have hterm1 : (Real.log (100000 / (2 * Real.pi))) ^ 2 / (4 * Real.pi) ≤
        (39 / 4 : ℝ) ^ 2 / (4 * 3.1415) := by
      gcongr
    have hterm2 : (0 : ℝ) ≤ 1 / (4 * Real.pi) := by positivity
    have hterm3 : (9 * Real.log 14 + 91) / 14 ≤ (9 * (8 / 3 : ℝ) + 91) / 14 := by linarith
    calc (∑ ρ ∈ Zf, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im))
        ≤ (Real.log (100000 / (2 * Real.pi))) ^ 2 / (4 * Real.pi) - 1 / (4 * Real.pi) +
            (9 * Real.log 14 + 91) / 14 := hbound
      _ ≤ (39 / 4 : ℝ) ^ 2 / (4 * 3.1415) - 0 + (9 * (8 / 3 : ℝ) + 91) / 14 := by linarith
      _ ≤ 16 := by norm_num
  have h2 := ExplicitPNT.DusartTable1.Modules.PowerQuarterWeights.1 Wlow 16 hpos Z hZ
  linarith

private lemma high_zero_cube_sum_le (Z : Finset ℂ)
    (hZ : ∀ ρ ∈ Z, RvM.IsNontrivialZero ρ) :
    (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Whigh |ρ.im|) ≤ 164 / 10 ^ 12 := by
  have hpos : ∀ Zp : Finset ℂ,
      (∀ ρ ∈ Zp, RvM.IsNontrivialZero ρ ∧ 0 < ρ.im) →
      (∑ ρ ∈ Zp, (RvM.zeroMult ρ : ℝ) * Whigh ρ.im) ≤ 82 / 10 ^ 12 := by
    intro Zp hZp
    classical
    let Zf := Zp.filter (fun ρ : ℂ => 100000 < ρ.im)
    have heq : (∑ ρ ∈ Zp, (RvM.zeroMult ρ : ℝ) * Whigh ρ.im) =
        ∑ ρ ∈ Zf, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im ^ 3) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ρ _
      by_cases h : 100000 < ρ.im <;> simp [Whigh, h]
    rw [heq]
    have hbound := ExplicitPNT.DusartTable1.Modules.ShiftedLogarithmicTail.2 Zf
      (fun ρ hρ => hZp ρ (Finset.mem_filter.mp hρ).1) 100000 (by norm_num)
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2)
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hlog1 : Real.log (100000 / (2 * Real.pi)) ≤ 39 / 4 := log_100000_div_two_pi_le
    have hlog2 : Real.log 100000 ≤ 12 := log_100000_le
    have hnum1 : 2 * Real.log (100000 / (2 * Real.pi)) + 1 ≤ 2 * (39 / 4 : ℝ) + 1 := by linarith
    have hterm1 : (2 * Real.log (100000 / (2 * Real.pi)) + 1) / (8 * Real.pi * 100000 ^ 2) ≤
        (2 * (39 / 4 : ℝ) + 1) / (8 * 3.1415 * 100000 ^ 2) := by
      have hpos1 : (0 : ℝ) ≤ 2 * (39 / 4 : ℝ) + 1 := by norm_num
      exact div_le_div₀ hpos1 hnum1 (by positivity) (by gcongr)
    have hterm2 : (18 * Real.log 100000 + 179) / 100000 ^ 3 ≤
        (18 * (12 : ℝ) + 179) / 100000 ^ 3 := by gcongr
    calc (∑ ρ ∈ Zf, (RvM.zeroMult ρ : ℝ) * (1 / ρ.im ^ 3))
        ≤ (2 * Real.log (100000 / (2 * Real.pi)) + 1) / (8 * Real.pi * 100000 ^ 2) +
            (18 * Real.log 100000 + 179) / 100000 ^ 3 := hbound
      _ ≤ (2 * (39 / 4 : ℝ) + 1) / (8 * 3.1415 * 100000 ^ 2) +
            (18 * (12 : ℝ) + 179) / 100000 ^ 3 := by linarith
      _ ≤ 82 / 10 ^ 12 := by norm_num
  have h2 := ExplicitPNT.DusartTable1.Modules.PowerQuarterWeights.1 Whigh (82 / 10 ^ 12) hpos Z hZ
  linarith

private lemma smoothed_zero_sum_bound (a h z : ℝ) (ha : 1 ≤ a) (hh : 0 < h)
    (haz : a + 2 * h ≤ z) :
    (∑' ρ : NontrivialZetaZero,
      ‖(RvM.zeroMult ρ.val : ℂ) * smoothedZeroKernel a h ρ.val‖) ≤
      32 * z ^ (1 / 2 : ℝ) + 4 * (164 / 10 ^ 12 : ℝ) * z ^ (23 / 8 : ℝ) / h ^ 2 := by
  have hsum : Summable (fun ρ : NontrivialZetaZero =>
      ‖(RvM.zeroMult ρ.val : ℂ) * smoothedZeroKernel a h ρ.val‖) :=
    (smoothed_zero_series_summable a h ha hh).norm
  have hz1 : 1 ≤ z := by linarith
  have hzpos : 0 < z := by linarith
  apply le_of_tendsto hsum.hasSum
  apply Filter.Eventually.of_forall
  intro S
  classical
  have hpt : ∀ ρ : NontrivialZetaZero,
      ‖(RvM.zeroMult ρ.val : ℂ) * smoothedZeroKernel a h ρ.val‖ ≤
        (RvM.zeroMult ρ.val : ℝ) *
          (z ^ (1 / 2 : ℝ) * Wlow |ρ.val.im| +
            (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * Whigh |ρ.val.im|) := by
    intro ρ
    have hnt : RvM.IsNontrivialZero ρ.val := ρ.property
    have him : 0 < |ρ.val.im| := abs_im_pos_of_nontrivial ρ.val hnt
    rw [norm_mul, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases hγ : |ρ.val.im| ≤ 100000
    · have hre : ρ.val.re = 1 / 2 := rh_up_to_1e5_abs ρ.val hnt hγ
      have hWlow : Wlow |ρ.val.im| = 1 / |ρ.val.im| := if_pos hγ
      have hWhigh : Whigh |ρ.val.im| = 0 := if_neg (not_lt.mpr hγ)
      rw [hWlow, hWhigh, mul_zero, add_zero]
      have hk := norm_smoothedZeroKernel_low a h (z ^ (1 / 2 : ℝ)) hh (by positivity)
        ρ.val hnt.2.1 him (fun y hy => by
          have hypos : 0 < y := by linarith [hy.1]
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hypos, hre]
          exact Real.rpow_le_rpow hypos.le (hy.2.trans haz) (by norm_num))
      simpa only [mul_one_div] using hk
    · push Not at hγ
      have hre : ρ.val.re ≤ 7 / 8 := re_le_seven_eighths ρ.val hnt
      have hWlow : Wlow |ρ.val.im| = 0 := if_neg (not_le.mpr hγ)
      have hWhigh : Whigh |ρ.val.im| = 1 / |ρ.val.im| ^ 3 := if_pos hγ
      rw [hWlow, hWhigh, mul_zero, zero_add]
      have hk := norm_smoothedZeroKernel_high a h (z ^ (7 / 8 : ℝ)) (by linarith) hh
        (by positivity) ρ.val him (fun y hy => by
          have hy1 : 1 ≤ y := ha.trans hy.1
          have hypos : 0 < y := by linarith
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hypos]
          calc y ^ ρ.val.re ≤ y ^ (7 / 8 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy1 hre
            _ ≤ z ^ (7 / 8 : ℝ) := Real.rpow_le_rpow hypos.le (hy.2.trans haz) (by norm_num))
      have hpow : z ^ (7 / 8 : ℝ) * (a + 2 * h) ^ 2 ≤ z ^ (23 / 8 : ℝ) := by
        calc z ^ (7 / 8 : ℝ) * (a + 2 * h) ^ 2
            ≤ z ^ (7 / 8 : ℝ) * z ^ 2 := by gcongr
          _ = z ^ (7 / 8 : ℝ) * z ^ (2 : ℝ) := by rw [← Real.rpow_two]
          _ = z ^ ((7 / 8 : ℝ) + 2) := (Real.rpow_add hzpos _ _).symm
          _ = z ^ (23 / 8 : ℝ) := by norm_num
      calc ‖smoothedZeroKernel a h ρ.val‖
          ≤ 4 * z ^ (7 / 8 : ℝ) * (a + 2 * h) ^ 2 / (h ^ 2 * |ρ.val.im| ^ 3) := hk
        _ = 4 * (z ^ (7 / 8 : ℝ) * (a + 2 * h) ^ 2) / (h ^ 2 * |ρ.val.im| ^ 3) := by ring
        _ ≤ 4 * z ^ (23 / 8 : ℝ) / (h ^ 2 * |ρ.val.im| ^ 3) := by gcongr
        _ = (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * (1 / |ρ.val.im| ^ 3) := by ring
  let Z : Finset ℂ := S.image Subtype.val
  have hZ : ∀ ρ ∈ Z, RvM.IsNontrivialZero ρ := by
    intro ρ hρ
    obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hρ
    exact τ.property
  have h1 : (∑ ρ ∈ S, ‖(RvM.zeroMult ρ.val : ℂ) * smoothedZeroKernel a h ρ.val‖) ≤
      ∑ ρ ∈ S, (RvM.zeroMult ρ.val : ℝ) *
        (z ^ (1 / 2 : ℝ) * Wlow |ρ.val.im| +
          (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * Whigh |ρ.val.im|) :=
    Finset.sum_le_sum (fun ρ _ => hpt ρ)
  have h2 : (∑ ρ ∈ S, (RvM.zeroMult ρ.val : ℝ) *
        (z ^ (1 / 2 : ℝ) * Wlow |ρ.val.im| +
          (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * Whigh |ρ.val.im|)) =
      z ^ (1 / 2 : ℝ) * (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Wlow |ρ.im|) +
      (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Whigh |ρ.im|) := by
    have himg1 : (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Wlow |ρ.im|) =
        ∑ ρ ∈ S, (RvM.zeroMult ρ.val : ℝ) * Wlow |ρ.val.im| :=
      Finset.sum_image (fun a _ b _ he => Subtype.val_injective he)
    have himg2 : (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Whigh |ρ.im|) =
        ∑ ρ ∈ S, (RvM.zeroMult ρ.val : ℝ) * Whigh |ρ.val.im| :=
      Finset.sum_image (fun a _ b _ he => Subtype.val_injective he)
    rw [himg1, himg2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ρ _
    ring
  have hlow := low_zero_sum_le_32 Z hZ
  have hhigh := high_zero_cube_sum_le Z hZ
  have h3 : z ^ (1 / 2 : ℝ) * (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Wlow |ρ.im|) +
      (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * (∑ ρ ∈ Z, (RvM.zeroMult ρ : ℝ) * Whigh |ρ.im|) ≤
      z ^ (1 / 2 : ℝ) * 32 + (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * (164 / 10 ^ 12 : ℝ) := by
    gcongr
  dsimp only
  calc (∑ ρ ∈ S, ‖(RvM.zeroMult ρ.val : ℂ) * smoothedZeroKernel a h ρ.val‖)
      ≤ z ^ (1 / 2 : ℝ) * 32 + (4 * z ^ (23 / 8 : ℝ) / h ^ 2) * (164 / 10 ^ 12 : ℝ) :=
        (h1.trans_eq h2).trans h3
    _ = 32 * z ^ (1 / 2 : ℝ) + 4 * (164 / 10 ^ 12 : ℝ) * z ^ (23 / 8 : ℝ) / h ^ 2 := by ring

/-! ### Step 4: Exponential decay helpers and pointwise |ψ(x) - x|, |θ(x) - x| bounds for x ≥ 10^8 -/

private lemma u_sq_mul_exp_neg_div_24_le (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-u / 24) ≤ 312 := by
  have h1 : u / 48 ≤ Real.exp (u / 48 - 1) := by
    have := Real.add_one_le_exp (u / 48 - 1)
    linarith
  have h2 : Real.exp 1 * (u / 48) ≤ Real.exp (u / 48) := by
    rw [Real.exp_sub] at h1
    have hepos := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_left h1 hepos.le
    rw [mul_div_cancel₀ _ hepos.ne'] at hmul
    exact hmul
  have hsq : (Real.exp 1 * (u / 48)) ^ 2 ≤ Real.exp (u / 24) := by
    have hnonneg : 0 ≤ Real.exp 1 * (u / 48) := by positivity
    calc (Real.exp 1 * (u / 48)) ^ 2 ≤ (Real.exp (u / 48)) ^ 2 := by gcongr
      _ = Real.exp (2 * (u / 48)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (u / 24) := by congr 1; ring
  have h3 : u ^ 2 * Real.exp (-u / 24) ≤ 48 ^ 2 / (Real.exp 1) ^ 2 := by
    rw [show -u / 24 = -(u / 24) by ring, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : u ^ 2 * (Real.exp 1) ^ 2 = 48 ^ 2 * (Real.exp 1 * (u / 48)) ^ 2 := by ring
    nlinarith
  have he : (2.718281828 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by
    have := exp_one_gt_271828.le
    gcongr
  calc u ^ 2 * Real.exp (-u / 24) ≤ 48 ^ 2 / (Real.exp 1) ^ 2 := h3
    _ ≤ 48 ^ 2 / (2.718281828 : ℝ) ^ 2 := by gcongr
    _ ≤ 312 := by norm_num

private lemma u_sq_mul_exp_neg_div_8_le (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-u / 8) ≤ 35 := by
  have h1 : u / 16 ≤ Real.exp (u / 16 - 1) := by
    have := Real.add_one_le_exp (u / 16 - 1)
    linarith
  have h2 : Real.exp 1 * (u / 16) ≤ Real.exp (u / 16) := by
    rw [Real.exp_sub] at h1
    have hepos := Real.exp_pos 1
    have hmul := mul_le_mul_of_nonneg_left h1 hepos.le
    rw [mul_div_cancel₀ _ hepos.ne'] at hmul
    exact hmul
  have hsq : (Real.exp 1 * (u / 16)) ^ 2 ≤ Real.exp (u / 8) := by
    have hnonneg : 0 ≤ Real.exp 1 * (u / 16) := by positivity
    calc (Real.exp 1 * (u / 16)) ^ 2 ≤ (Real.exp (u / 16)) ^ 2 := by gcongr
      _ = Real.exp (2 * (u / 16)) := by rw [sq, ← Real.exp_add]; congr 1; ring
      _ = Real.exp (u / 8) := by congr 1; ring
  have h3 : u ^ 2 * Real.exp (-u / 8) ≤ 16 ^ 2 / (Real.exp 1) ^ 2 := by
    rw [show -u / 8 = -(u / 8) by ring, Real.exp_neg, ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity)]
    have : u ^ 2 * (Real.exp 1) ^ 2 = 16 ^ 2 * (Real.exp 1 * (u / 16)) ^ 2 := by ring
    nlinarith
  have he : (2.718281828 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by
    have := exp_one_gt_271828.le
    gcongr
  calc u ^ 2 * Real.exp (-u / 8) ≤ 16 ^ 2 / (Real.exp 1) ^ 2 := h3
    _ ≤ 16 ^ 2 / (2.718281828 : ℝ) ^ 2 := by gcongr
    _ ≤ 35 := by norm_num

private lemma exp_9_ge : (8103 : ℝ) ≤ Real.exp 9 := by
  calc (8103 : ℝ) ≤ (2.718281828 : ℝ) ^ 9 := by norm_num
    _ ≤ Real.exp ((9 : ℕ) : ℝ) := exp_nat_ge 9
    _ = Real.exp 9 := by norm_num

private lemma u_sq_mul_exp_neg_half_le_18 (u : ℝ) (hu : 18 ≤ u) :
    u ^ 2 * Real.exp (-u / 2) ≤ 4 / 100 := by
  have h1 : u / 18 ≤ Real.exp ((u - 18) / 18) := by
    have := Real.add_one_le_exp ((u - 18) / 18)
    linarith
  have hsq : u ^ 2 ≤ 18 ^ 2 * Real.exp (2 * (u - 18) / 18) := by
    have hnonneg : 0 ≤ u / 18 := by linarith
    have hs : (u / 18) ^ 2 ≤ (Real.exp ((u - 18) / 18)) ^ 2 := by gcongr
    rw [sq (Real.exp _), ← Real.exp_add,
      show (u - 18) / 18 + (u - 18) / 18 = 2 * (u - 18) / 18 by ring] at hs
    nlinarith
  have hexp_dec : Real.exp (2 * (u - 18) / 18) * Real.exp (-u / 2) ≤ Real.exp (-9 : ℝ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h2 : u ^ 2 * Real.exp (-u / 2) ≤ 18 ^ 2 * Real.exp (-9 : ℝ) := by
    calc u ^ 2 * Real.exp (-u / 2)
        ≤ (18 ^ 2 * Real.exp (2 * (u - 18) / 18)) * Real.exp (-u / 2) := by gcongr
      _ = 18 ^ 2 * (Real.exp (2 * (u - 18) / 18) * Real.exp (-u / 2)) := by ring
      _ ≤ 18 ^ 2 * Real.exp (-9 : ℝ) := by gcongr
  rw [Real.exp_neg, ← div_eq_mul_inv] at h2
  calc u ^ 2 * Real.exp (-u / 2) ≤ 18 ^ 2 / Real.exp 9 := h2
    _ ≤ 18 ^ 2 / 8103 := by gcongr; exact exp_9_ge
    _ ≤ 4 / 100 := by norm_num

private lemma exp_half_23_ge : (98700 : ℝ) ≤ Real.exp (23 / 2 : ℝ) := by
  have hsq : (98700 : ℝ) ^ 2 ≤ (Real.exp (23 / 2 : ℝ)) ^ 2 := by
    rw [sq (Real.exp (23 / 2 : ℝ)), ← Real.exp_add,
      show (23 / 2 : ℝ) + 23 / 2 = ((23 : ℕ) : ℝ) by norm_num]
    calc (98700 : ℝ) ^ 2 ≤ (2.718281828 : ℝ) ^ 23 := by norm_num
      _ ≤ Real.exp ((23 : ℕ) : ℝ) := exp_nat_ge 23
  nlinarith [Real.exp_pos (23 / 2 : ℝ)]

private lemma u_sq_mul_exp_neg_half_le (u : ℝ) (hu : 23 ≤ u) :
    u ^ 2 * Real.exp (-u / 2) ≤ 54 / 10000 := by
  have h1 : u / 23 ≤ Real.exp ((u - 23) / 23) := by
    have := Real.add_one_le_exp ((u - 23) / 23)
    linarith
  have hsq : u ^ 2 ≤ 23 ^ 2 * Real.exp (2 * (u - 23) / 23) := by
    have hnonneg : 0 ≤ u / 23 := by linarith
    have hs : (u / 23) ^ 2 ≤ (Real.exp ((u - 23) / 23)) ^ 2 := by gcongr
    rw [sq (Real.exp _), ← Real.exp_add,
      show (u - 23) / 23 + (u - 23) / 23 = 2 * (u - 23) / 23 by ring] at hs
    nlinarith
  have hexp_dec : Real.exp (2 * (u - 23) / 23) * Real.exp (-u / 2) ≤ Real.exp (-23 / 2 : ℝ) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  have h2 : u ^ 2 * Real.exp (-u / 2) ≤ 23 ^ 2 * Real.exp (-23 / 2 : ℝ) := by
    calc u ^ 2 * Real.exp (-u / 2)
        ≤ (23 ^ 2 * Real.exp (2 * (u - 23) / 23)) * Real.exp (-u / 2) := by
          gcongr
      _ = 23 ^ 2 * (Real.exp (2 * (u - 23) / 23) * Real.exp (-u / 2)) := by ring
      _ ≤ 23 ^ 2 * Real.exp (-23 / 2 : ℝ) := by gcongr
  rw [show (-23 / 2 : ℝ) = -(23 / 2 : ℝ) by ring, Real.exp_neg, ← div_eq_mul_inv] at h2
  calc u ^ 2 * Real.exp (-u / 2) ≤ 23 ^ 2 / Real.exp (23 / 2 : ℝ) := h2
    _ ≤ 23 ^ 2 / 98700 := by gcongr; exact exp_half_23_ge
    _ ≤ 54 / 10000 := by norm_num

private lemma abs_psi_sub_le_of_exp23 {x : ℝ} (hx : Real.exp 23 ≤ x) :
    |Chebyshev.psi x - x| ≤ (695 / 1000 : ℝ) * x / (Real.log x) ^ 2 := by
  let u : ℝ := Real.log x
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 23) hx
  have hu : 23 ≤ u := by
    dsimp [u]
    have := Real.log_le_log (Real.exp_pos 23) hx
    rwa [Real.log_exp] at this
  have hupos : 0 < u := by linarith
  have hexpu : Real.exp u = x := Real.exp_log hxpos
  let c : ℝ := 11 / 10000
  let h : ℝ := c * x ^ (23 / 24 : ℝ)
  have hhpos : 0 < h := by dsimp [h, c]; positivity
  have hx_rpow_eq : ∀ r : ℝ, x ^ r = Real.exp (r * u) := by
    intro r
    rw [← hexpu, ← Real.exp_mul]
    congr 1; ring
  have h_eq : h = c * Real.exp (23 / 24 * u) := by
    dsimp [h]; rw [hx_rpow_eq]
  have hr_le : h ≤ c * x := by
    rw [h_eq, ← hexpu]
    gcongr
    linarith
  have h_over_x : h = c * Real.exp (-u / 24) * x := by
    rw [h_eq, ← hexpu, mul_assoc, ← Real.exp_add]
    congr 2; ring
  let z : ℝ := (10022 / 10000 : ℝ) * x
  have hxz : x + 2 * h ≤ z := by
    dsimp [z, c] at hr_le ⊢
    linarith
  have ha_lo : 1 ≤ x - 2 * h := by
    have hx_ge : (1000 : ℝ) ≤ x := by
      calc (1000 : ℝ) ≤ (2.718281828 : ℝ) ^ 23 := by norm_num
        _ ≤ Real.exp ((23 : ℕ) : ℝ) := exp_nat_ge 23
        _ = Real.exp 23 := by norm_num
        _ ≤ x := hx
    dsimp [c] at hr_le
    linarith
  have ha_hi : 1 ≤ x := by linarith
  let E : ℝ := 2 + (32 * z ^ (1 / 2 : ℝ) +
      4 * (164 / 10 ^ 12 : ℝ) * z ^ (23 / 8 : ℝ) / h ^ 2) +
      512 * z ^ (3 / 2 : ℝ) / h ^ 2
  have havg_bound : ∀ a : ℝ, 1 ≤ a → a + 2 * h ≤ z →
      |doubleBoxAverage Chebyshev.psi a h - (a + h)| ≤ E := by
    intro a ha haz
    have hmain := doubleBoxAverage_psi_error_zero_sum a h ha hhpos
    have hzero := smoothed_zero_sum_bound a h z ha hhpos haz
    have hperron : 512 * (a + 2 * h) ^ (3 / 2 : ℝ) / h ^ 2 ≤ 512 * z ^ (3 / 2 : ℝ) / h ^ 2 := by
      gcongr
    dsimp [E]
    linarith
  have hlo : |doubleBoxAverage Chebyshev.psi (x - 2 * h) h - (x - h)| ≤ E := by
    have := havg_bound (x - 2 * h) ha_lo (by linarith)
    simpa only [show x - 2 * h + h = x - h by ring] using this
  have hhi : |doubleBoxAverage Chebyshev.psi x h - (x + h)| ≤ E :=
    havg_bound x ha_hi hxz
  have hpsi : |Chebyshev.psi x - x| ≤ E + h :=
    psi_error_of_double_average_errors x h E hhpos hlo hhi
  have hfac_half : (10022 / 10000 : ℝ) ^ (1 / 2 : ℝ) ≤ 10011 / 10000 := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfac_238 : (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) ≤ 10067 / 10000 := by
    calc (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ)
        ≤ (10022 / 10000 : ℝ) ^ ((3 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (10022 / 10000 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
      _ ≤ 10067 / 10000 := by norm_num
  have hfac_32 : (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) ≤ 10045 / 10000 := by
    calc (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ)
        ≤ (10022 / 10000 : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = (10022 / 10000 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      _ ≤ 10045 / 10000 := by norm_num
  have hz_rpow : ∀ r : ℝ, z ^ r = (10022 / 10000 : ℝ) ^ r * x ^ r := fun r =>
    Real.mul_rpow (by norm_num) hxpos.le
  have htermB : 4 * (164 / 10 ^ 12 : ℝ) * z ^ (23 / 8 : ℝ) / h ^ 2 ≤
      (55 / 100000 : ℝ) * Real.exp (-u / 24) * x := by
    rw [hz_rpow, hx_rpow_eq, h_eq, mul_pow, sq (Real.exp _), ← Real.exp_add, ← hexpu]
    have hexp_id : Real.exp (23 / 8 * u) / Real.exp (23 / 24 * u + 23 / 24 * u) =
        Real.exp (-u / 24) * Real.exp u := by
      rw [← Real.exp_sub, ← Real.exp_add]; congr 1; ring
    have hrearr : 4 * (164 / 10 ^ 12 : ℝ) *
        ((10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) * Real.exp (23 / 8 * u)) /
        (c ^ 2 * Real.exp (23 / 24 * u + 23 / 24 * u)) =
        (4 * (164 / 10 ^ 12 : ℝ) * (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) / c ^ 2) *
          (Real.exp (23 / 8 * u) / Real.exp (23 / 24 * u + 23 / 24 * u)) := by ring
    rw [hrearr, hexp_id]
    have hcoeff : 4 * (164 / 10 ^ 12 : ℝ) * (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) / c ^ 2 ≤
        55 / 100000 := by
      calc 4 * (164 / 10 ^ 12 : ℝ) * (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) / c ^ 2
          ≤ 4 * (164 / 10 ^ 12 : ℝ) * (10067 / 10000 : ℝ) / c ^ 2 := by gcongr
        _ ≤ 55 / 100000 := by dsimp [c]; norm_num
    calc (4 * (164 / 10 ^ 12 : ℝ) * (10022 / 10000 : ℝ) ^ (23 / 8 : ℝ) / c ^ 2) *
          (Real.exp (-u / 24) * Real.exp u)
        ≤ (55 / 100000 : ℝ) * (Real.exp (-u / 24) * Real.exp u) := by gcongr
      _ = (55 / 100000 : ℝ) * Real.exp (-u / 24) * Real.exp u := by ring
  have htermC : 32 * z ^ (1 / 2 : ℝ) ≤ (321 / 10 : ℝ) * Real.exp (-u / 2) * x := by
    rw [hz_rpow, hx_rpow_eq, ← hexpu]
    have hexp_id : Real.exp (1 / 2 * u) = Real.exp (-u / 2) * Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_id]
    have hcoeff : 32 * (10022 / 10000 : ℝ) ^ (1 / 2 : ℝ) ≤ 321 / 10 := by
      calc 32 * (10022 / 10000 : ℝ) ^ (1 / 2 : ℝ)
          ≤ 32 * (10011 / 10000 : ℝ) := by gcongr
        _ ≤ 321 / 10 := by norm_num
    calc 32 * ((10022 / 10000 : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (-u / 2) * Real.exp u))
        = (32 * (10022 / 10000 : ℝ) ^ (1 / 2 : ℝ)) * (Real.exp (-u / 2) * Real.exp u) := by ring
      _ ≤ (321 / 10 : ℝ) * (Real.exp (-u / 2) * Real.exp u) := by gcongr
      _ = (321 / 10 : ℝ) * Real.exp (-u / 2) * Real.exp u := by ring
  have htermD : (2 : ℝ) ≤ (1 / 10000 : ℝ) * Real.exp (-u / 2) * x := by
    rw [← hexpu]
    have h1 : Real.exp (-u / 2) * Real.exp u = Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, h1]
    have h2 : (98700 : ℝ) ≤ Real.exp (u / 2) :=
      exp_half_23_ge.trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  have htermE : 512 * z ^ (3 / 2 : ℝ) / h ^ 2 ≤ (5 / 10 : ℝ) * Real.exp (-u / 2) * x := by
    rw [hz_rpow, hx_rpow_eq, h_eq, mul_pow, sq (Real.exp _), ← Real.exp_add, ← hexpu]
    have hexp_id : Real.exp (3 / 2 * u) / Real.exp (23 / 24 * u + 23 / 24 * u) =
        Real.exp (-11 / 12 * u) * (Real.exp (-u / 2) * Real.exp u) := by
      rw [← Real.exp_sub, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hrearr : 512 * ((10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) * Real.exp (3 / 2 * u)) /
        (c ^ 2 * Real.exp (23 / 24 * u + 23 / 24 * u)) =
        (512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2) *
          (Real.exp (3 / 2 * u) / Real.exp (23 / 24 * u + 23 / 24 * u)) := by ring
    rw [hrearr, hexp_id]
    have hcoeff : 512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2 ≤ 426000000 := by
      calc 512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2
          ≤ 512 * (10045 / 10000 : ℝ) / c ^ 2 := by gcongr
        _ ≤ 426000000 := by dsimp [c]; norm_num
    have hexp21 : Real.exp (-11 / 12 * u) ≤ (1 / 1000000000 : ℝ) := by
      have hle : -11 / 12 * u ≤ -21 := by linarith
      calc Real.exp (-11 / 12 * u) ≤ Real.exp (-21 : ℝ) := Real.exp_le_exp.mpr hle
        _ = (Real.exp (21 : ℝ))⁻¹ := Real.exp_neg 21
        _ ≤ ((2.718281828 : ℝ) ^ 21)⁻¹ := by
          gcongr
          simpa using exp_nat_ge 21
        _ ≤ 1 / 1000000000 := by norm_num
    have hprod : (512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2) * Real.exp (-11 / 12 * u) ≤
        5 / 10 := by
      calc (512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2) * Real.exp (-11 / 12 * u)
          ≤ 426000000 * (1 / 1000000000 : ℝ) := by gcongr
        _ ≤ 5 / 10 := by norm_num
    calc (512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2) *
          (Real.exp (-11 / 12 * u) * (Real.exp (-u / 2) * Real.exp u))
        = ((512 * (10022 / 10000 : ℝ) ^ (3 / 2 : ℝ) / c ^ 2) * Real.exp (-11 / 12 * u)) *
          (Real.exp (-u / 2) * Real.exp u) := by ring
      _ ≤ (5 / 10 : ℝ) * (Real.exp (-u / 2) * Real.exp u) := by gcongr
      _ = (5 / 10 : ℝ) * Real.exp (-u / 2) * Real.exp u := by ring
  have hsum_all : E + h ≤
      ((11 / 10000 + 55 / 100000 : ℝ) * Real.exp (-u / 24) +
        (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * Real.exp (-u / 2)) * x := by
    dsimp [E, c] at h_over_x ⊢
    linarith
  have hdec1 := u_sq_mul_exp_neg_div_24_le u hupos.le
  have hdec2 := u_sq_mul_exp_neg_half_le u hu
  rw [le_div_iff₀ (sq_pos_of_pos hupos)]
  have hfin : ((11 / 10000 + 55 / 100000 : ℝ) * Real.exp (-u / 24) +
      (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * Real.exp (-u / 2)) * u ^ 2 ≤ 695 / 1000 := by
    calc ((11 / 10000 + 55 / 100000 : ℝ) * Real.exp (-u / 24) +
          (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * Real.exp (-u / 2)) * u ^ 2
        = (11 / 10000 + 55 / 100000 : ℝ) * (u ^ 2 * Real.exp (-u / 24)) +
          (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * (u ^ 2 * Real.exp (-u / 2)) := by ring
      _ ≤ (11 / 10000 + 55 / 100000 : ℝ) * 312 +
          (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * (54 / 10000) := by gcongr
      _ ≤ 695 / 1000 := by norm_num
  calc |Chebyshev.psi x - x| * u ^ 2
      ≤ (E + h) * u ^ 2 := by gcongr
    _ ≤ (((11 / 10000 + 55 / 100000 : ℝ) * Real.exp (-u / 24) +
          (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * Real.exp (-u / 2)) * x) * u ^ 2 := by gcongr
    _ = (((11 / 10000 + 55 / 100000 : ℝ) * Real.exp (-u / 24) +
          (321 / 10 + 1 / 10000 + 5 / 10 : ℝ) * Real.exp (-u / 2)) * u ^ 2) * x := by ring
    _ ≤ (695 / 1000 : ℝ) * x := by gcongr

private lemma abs_psi_sub_le_inv_log_sq {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    |Chebyshev.psi x - x| ≤ (70 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := by linarith [log_gt_18 hx]
  by_cases h23 : x < Real.exp 23
  · have hpsi := TaoFivePrimes.schoenfeld_psi_error_to_exp23 x hx h23
    have hlog23 : Real.log x < 23 := by
      have := Real.log_lt_log hxpos h23
      rwa [Real.log_exp] at this
    have h1 : x / (40 * Real.log x) ≤ (70 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsqlog : (Real.log x) ^ 2 ≤ 23 * Real.log x := by nlinarith
      nlinarith
    exact hpsi.trans h1
  · push Not at h23
    have hpsi := abs_psi_sub_le_of_exp23 h23
    have hle : (695 / 1000 : ℝ) * x / (Real.log x) ^ 2 ≤
        (70 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    exact hpsi.trans hle

private lemma psi_sub_theta_le_sqrt {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ (12 / 10 : ℝ) * Real.sqrt x := by
  have hxpos : 0 < x := by linarith
  have h1 := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
  have h2 := TaoFivePrimes.rosser_schoenfeld_psi_le (x ^ (2 : ℝ)⁻¹) (Real.rpow_pos_of_pos hxpos _)
  have h3 := TaoFivePrimes.rosser_schoenfeld_psi_le (x ^ (3 : ℝ)⁻¹) (Real.rpow_pos_of_pos hxpos _)
  have h5 := TaoFivePrimes.rosser_schoenfeld_psi_le (x ^ (5 : ℝ)⁻¹) (Real.rpow_pos_of_pos hxpos _)
  have hsq : x ^ (2 : ℝ)⁻¹ = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h3_le : x ^ (3 : ℝ)⁻¹ ≤ Real.sqrt x / 20 := by
    rw [← hsq, le_div_iff₀ (by norm_num : (0 : ℝ) < 20)]
    have h6 : (20 : ℝ) ≤ x ^ (6 : ℝ)⁻¹ := by
      have h20 : (20 : ℝ) ^ (6 : ℝ) ≤ x := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        linarith
      calc (20 : ℝ) = ((20 : ℝ) ^ (6 : ℝ)) ^ (6 : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ x ^ (6 : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h20 (by norm_num)
    calc x ^ (3 : ℝ)⁻¹ * 20 ≤ x ^ (3 : ℝ)⁻¹ * x ^ (6 : ℝ)⁻¹ := by gcongr
      _ = x ^ ((3 : ℝ)⁻¹ + (6 : ℝ)⁻¹) := (Real.rpow_add hxpos _ _).symm
      _ = x ^ (2 : ℝ)⁻¹ := by norm_num
  have h5_le : x ^ (5 : ℝ)⁻¹ ≤ x ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hsq] at h1 h2
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  norm_num at h2 h3 h5
  linarith

private lemma abs_theta_sub_le_inv_log_sq {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    |Chebyshev.theta x - x| ≤ (71 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hlog18 : (18 : ℝ) < Real.log x := log_gt_18 hx
  have hlogpos : 0 < Real.log x := by linarith
  have hgap_nonneg : 0 ≤ Chebyshev.psi x - Chebyshev.theta x :=
    sub_nonneg.mpr (Chebyshev.theta_le_psi x)
  have hgap : Chebyshev.psi x - Chebyshev.theta x ≤ (12 / 10 : ℝ) * Real.sqrt x :=
    psi_sub_theta_le_sqrt hx
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
    have heq : Chebyshev.theta x - x =
        (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [heq]
    calc |(Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x)|
        ≤ |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := abs_sub _ _
      _ = |Chebyshev.psi x - x| + (Chebyshev.psi x - Chebyshev.theta x) := by
        rw [abs_of_nonneg hgap_nonneg]
  by_cases h23 : x < Real.exp 23
  · have hpsi := TaoFivePrimes.schoenfeld_psi_error_to_exp23 x hx h23
    have hlog23 : Real.log x < 23 := by
      have := Real.log_lt_log hxpos h23
      rwa [Real.log_exp] at this
    have h1 : x / (40 * Real.log x) ≤ (23 / 40 : ℝ) * x / (Real.log x) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsqlog : (Real.log x) ^ 2 ≤ 23 * Real.log x := by nlinarith
      calc x * (Real.log x) ^ 2 ≤ x * (23 * Real.log x) := by gcongr
        _ = (23 / 40 : ℝ) * x * (40 * Real.log x) := by ring
    have hsqrt_le : (12 / 10 : ℝ) * Real.sqrt x ≤ (7 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
      have hsqx : (10000 : ℝ) ≤ Real.sqrt x := by
        rw [Real.le_sqrt (by norm_num) hxpos.le]; linarith
      rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
      have hsq_eq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
      have hlog_sq : (Real.log x) ^ 2 ≤ 23 ^ 2 := by nlinarith
      nlinarith
    have hcomb : (23 / 40 : ℝ) * x / (Real.log x) ^ 2 + (7 / 100 : ℝ) * x / (Real.log x) ^ 2 ≤
        (71 / 100 : ℝ) * x / (Real.log x) ^ 2 := by
      rw [← add_div, ← add_mul]
      gcongr
      norm_num
    linarith
  · push Not at h23
    have hpsi := abs_psi_sub_le_of_exp23 h23
    have hu : 23 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 23) h23
      rwa [Real.log_exp] at this
    have hsqrt_le : (12 / 10 : ℝ) * Real.sqrt x ≤ (15 / 1000 : ℝ) * x / (Real.log x) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hlogpos)]
      have hhexp : Real.sqrt x = Real.exp (-Real.log x / 2) * x := by
        calc Real.sqrt x = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
          _ = (Real.exp (Real.log x)) ^ (1 / 2 : ℝ) := by rw [Real.exp_log hxpos]
          _ = Real.exp (Real.log x * (1 / 2 : ℝ)) := (Real.exp_mul _ _).symm
          _ = Real.exp (-Real.log x / 2 + Real.log x) := by congr 1; ring
          _ = Real.exp (-Real.log x / 2) * Real.exp (Real.log x) := Real.exp_add _ _
          _ = Real.exp (-Real.log x / 2) * x := by rw [Real.exp_log hxpos]
      rw [hhexp]
      have hdec := u_sq_mul_exp_neg_half_le (Real.log x) hu
      calc (12 / 10 : ℝ) * (Real.exp (-Real.log x / 2) * x) * (Real.log x) ^ 2
          = (12 / 10 : ℝ) * ((Real.log x) ^ 2 * Real.exp (-Real.log x / 2)) * x := by ring
        _ ≤ (12 / 10 : ℝ) * (54 / 10000 : ℝ) * x := by gcongr
        _ ≤ (15 / 1000 : ℝ) * x := by nlinarith
    have hcomb : (695 / 1000 : ℝ) * x / (Real.log x) ^ 2 + (15 / 1000 : ℝ) * x / (Real.log x) ^ 2 =
        (71 / 100 : ℝ) * x / (Real.log x) ^ 2 := by ring
    linarith

/-! ### Step 5: Tail integral primitives and Mertens kernel helpers -/

private noncomputable def mertensK (t : ℝ) : ℝ :=
  (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

private noncomputable def psiErr (t : ℝ) : ℝ :=
  Chebyshev.psi t - t

private lemma measurable_mertensK : Measurable mertensK := by
  unfold mertensK
  exact (Real.measurable_log.add measurable_const).div
    ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2))

private lemma measurable_psiErr : Measurable psiErr :=
  Chebyshev.psi_mono.measurable.sub measurable_id

private lemma mertensK_pos {t : ℝ} (ht : 1 < t) : 0 < mertensK t := by
  have htpos : 0 < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos ht
  dsimp [mertensK]
  positivity

private lemma mertensK_le_inv_sq {x t : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) (ht : x < t) :
    mertensK t ≤ ((19 / 18 : ℝ) / Real.log x) * t ^ (-2 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have htpos : 0 < t := by linarith
  have hlogx18 : (18 : ℝ) < Real.log x := log_gt_18 hx
  have hlogx : 0 < Real.log x := by linarith
  have hlogxt : Real.log x ≤ Real.log t := Real.log_le_log hxpos ht.le
  have hlogt : 0 < Real.log t := by linarith
  have hfac : (Real.log t + 1) / (Real.log t) ^ 2 ≤ (19 / 18 : ℝ) / Real.log x := by
    have h1 : (Real.log t + 1) / (Real.log t) ^ 2 = 1 / Real.log t + 1 / (Real.log t) ^ 2 := by
      field_simp [hlogt.ne']
    rw [h1]
    have h2 : 1 / Real.log t ≤ 1 / Real.log x := one_div_le_one_div_of_le hlogx hlogxt
    have h3 : 1 / (Real.log t) ^ 2 ≤ 1 / (18 * Real.log x) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    have h4 : 1 / Real.log x + 1 / (18 * Real.log x) = (19 / 18 : ℝ) / Real.log x := by
      field_simp [hlogx.ne']; ring
    linarith
  have hpow : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg htpos.le, Real.rpow_natCast]
  dsimp [mertensK]
  rw [hpow, show (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) =
      ((Real.log t + 1) / (Real.log t) ^ 2) * (t ^ 2)⁻¹ by field_simp [htpos.ne', hlogt.ne']]
  gcongr

private lemma integral_Ioi_inv_mul_log_pow (x : ℝ) (hx : 1 < x) (k : ℕ) (hk : 2 ≤ k) :
    IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t) ^ k)) (Ioi x) ∧
      (∫ t in Ioi x, 1 / (t * (Real.log t) ^ k)) =
        1 / (((k - 1 : ℕ) : ℝ) * (Real.log x) ^ (k - 1)) := by
  let m : ℕ := k - 1
  have hm_pos : 0 < m := by omega
  have hmk : m + 1 = k := by omega
  let g : ℝ → ℝ := fun t => -(1 / ((m : ℝ) * (Real.log t) ^ m))
  have hderiv : ∀ t ∈ Ici x, HasDerivAt g (1 / (t * (Real.log t) ^ k)) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hx ht
    have htpos : 0 < t := by linarith
    have hlogpos : 0 < Real.log t := Real.log_pos ht1
    have hlog_ne : Real.log t ≠ 0 := hlogpos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have h1 : HasDerivAt (fun y : ℝ => (Real.log y) ^ m)
        ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹) t :=
      (Real.hasDerivAt_log htpos.ne').pow m
    have h2 : HasDerivAt (fun y : ℝ => (m : ℝ) * (Real.log y) ^ m)
        ((m : ℝ) * ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹)) t :=
      h1.const_mul (m : ℝ)
    have hden_ne : (m : ℝ) * (Real.log t) ^ m ≠ 0 := mul_ne_zero hm_ne (pow_ne_zero m hlog_ne)
    have h3 : HasDerivAt (fun y : ℝ => ((m : ℝ) * (Real.log y) ^ m)⁻¹)
        (-((m : ℝ) * ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹)) /
          ((m : ℝ) * (Real.log t) ^ m) ^ 2) t :=
      h2.inv hden_ne
    have h4 : HasDerivAt (fun y : ℝ => -(((m : ℝ) * (Real.log y) ^ m)⁻¹))
        (-(-((m : ℝ) * ((m : ℝ) * (Real.log t) ^ (m - 1) * t⁻¹)) /
          ((m : ℝ) * (Real.log t) ^ m) ^ 2)) t :=
      h3.neg
    have hgeq : g = fun y : ℝ => -(((m : ℝ) * (Real.log y) ^ m)⁻¹) := by
      funext y; simp [g]
    rw [hgeq]
    convert h4 using 1
    have hpow_m : (Real.log t) ^ m = (Real.log t) ^ (m - 1) * Real.log t := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    have hpow_k : (Real.log t) ^ k = (Real.log t) ^ m * Real.log t := by
      rw [← hmk, pow_succ]
    rw [hpow_k, hpow_m]
    field_simp [htpos.ne', hlog_ne, hm_ne]
  have hnonneg : ∀ t ∈ Ioi x, 0 ≤ 1 / (t * (Real.log t) ^ k) := by
    intro t ht
    have ht1 : 1 < t := lt_trans hx ht
    have hlogpos : 0 < Real.log t := Real.log_pos ht1
    positivity
  have htend : Tendsto g atTop (𝓝 0) := by
    have hlog_top : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
    have hpow_top : Tendsto (fun t : ℝ => (Real.log t) ^ m) atTop atTop :=
      (tendsto_pow_atTop hm_pos.ne').comp hlog_top
    have hmul_top : Tendsto (fun t : ℝ => (m : ℝ) * (Real.log t) ^ m) atTop atTop :=
      Tendsto.const_mul_atTop (Nat.cast_pos.mpr hm_pos) hpow_top
    have hinv : Tendsto (fun t : ℝ => 1 / ((m : ℝ) * (Real.log t) ^ m)) atTop (𝓝 0) := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hmul_top
    simpa only [g, neg_zero] using hinv.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend, ?_⟩
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  dsimp [g, m] at hint
  linarith

/-! ### Step 6: Scaling identity for `doubleBoxAverage` -/

private lemma boxAverage_mul_eq (f : ℝ → ℝ) (y t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    boxAverage f y (δ * t) = (1 / δ) * ∫ u in Ioc 0 δ, f (y + t * u) := by
  dsimp [boxAverage]
  have hcomp := intervalIntegral.integral_comp_mul_left (fun s => f (y + s))
    (a := (0 : ℝ)) (b := δ) ht.ne'
  simp only [mul_zero, smul_eq_mul] at hcomp
  rw [intervalIntegral.integral_of_le hδ.le] at hcomp
  rw [mul_comm δ t, ← show t * (∫ u in Ioc 0 δ, f (y + t * u)) =
      ∫ s in (0 : ℝ)..(t * δ), f (y + s) by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]]
  field_simp [ht.ne', hδ.ne']

private lemma doubleBoxAverage_mul_eq (f : ℝ → ℝ) (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    doubleBoxAverage f t (δ * t) =
      (1 / δ ^ 2) * ∫ u₁ in Ioc 0 δ, ∫ u₂ in Ioc 0 δ, f ((1 + u₁ + u₂) * t) := by
  dsimp [doubleBoxAverage]
  rw [boxAverage_mul_eq _ t t δ ht hδ]
  have hinner : (fun u₁ : ℝ => boxAverage f (t + t * u₁) (δ * t)) =
      fun u₁ : ℝ => (1 / δ) * ∫ u₂ in Ioc 0 δ, f ((1 + u₁ + u₂) * t) := by
    funext u₁
    rw [boxAverage_mul_eq f (t + t * u₁) t δ ht hδ]
    congr 1
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro u₂ _
    dsimp only
    rw [show t + t * u₁ + t * u₂ = (1 + u₁ + u₂) * t by ring]
  rw [hinner, MeasureTheory.integral_const_mul]
  ring

private lemma doubleBoxAverage_psiErr_eq (t δ : ℝ) (ht : 0 < t) (hδ : 0 < δ) :
    doubleBoxAverage Chebyshev.psi t (δ * t) - (t + δ * t) =
      (1 / δ ^ 2) * ∫ u₁ in Ioc 0 δ, ∫ u₂ in Ioc 0 δ, psiErr ((1 + u₁ + u₂) * t) := by
  have hid : t + δ * t = doubleBoxAverage (fun s => s) t (δ * t) :=
    (doubleBoxAverage_identity t (δ * t) (mul_pos hδ ht).ne').symm
  rw [hid, doubleBoxAverage_mul_eq Chebyshev.psi t δ ht hδ,
    doubleBoxAverage_mul_eq (fun s => s) t δ ht hδ, ← mul_sub]
  congr 1
  have hpsi_int2 : ∀ u₁ : ℝ,
      IntegrableOn (fun u₂ : ℝ => Chebyshev.psi ((1 + u₁ + u₂) * t)) (Ioc 0 δ) := by
    intro u₁
    have hmono : Monotone (fun u₂ : ℝ => Chebyshev.psi ((1 + u₁ + u₂) * t)) := fun a b hab =>
      Chebyshev.psi_mono (by nlinarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hmono.intervalIntegrable
  have hid_int2 : ∀ u₁ : ℝ,
      IntegrableOn (fun u₂ : ℝ => (1 + u₁ + u₂) * t) (Ioc 0 δ) := by
    intro u₁
    have hcont : Continuous (fun u₂ : ℝ => (1 + u₁ + u₂) * t) := by fun_prop
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp
      (hcont.intervalIntegrable 0 δ)
  have hpsi_int1 : IntegrableOn
      (fun u₁ : ℝ => ∫ u₂ in Ioc 0 δ, Chebyshev.psi ((1 + u₁ + u₂) * t)) (Ioc 0 δ) := by
    have hmono : Monotone (fun u₁ : ℝ => ∫ u₂ in Ioc 0 δ, Chebyshev.psi ((1 + u₁ + u₂) * t)) := by
      intro a b hab
      exact MeasureTheory.setIntegral_mono_on (hpsi_int2 a) (hpsi_int2 b) measurableSet_Ioc
        fun u₂ _ => Chebyshev.psi_mono (by nlinarith)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hmono.intervalIntegrable
  have hid_int1 : IntegrableOn
      (fun u₁ : ℝ => ∫ u₂ in Ioc 0 δ, (1 + u₁ + u₂) * t) (Ioc 0 δ) := by
    have hmono : Monotone (fun u₁ : ℝ => ∫ u₂ in Ioc 0 δ, (1 + u₁ + u₂) * t) := by
      intro a b hab
      exact MeasureTheory.setIntegral_mono_on (hid_int2 a) (hid_int2 b) measurableSet_Ioc
        fun u₂ _ => by nlinarith
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).mp hmono.intervalIntegrable
  rw [← MeasureTheory.integral_sub hpsi_int1 hid_int1]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro u₁ _
  dsimp only
  rw [← MeasureTheory.integral_sub (hpsi_int2 u₁) (hid_int2 u₁)]
  rfl

/-! ### Step 7: Shift difference bound for the Mertens tail integral -/

private lemma integrableOn_psiErr_mul_mertensK {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    IntegrableOn (fun t : ℝ => psiErr t * mertensK t) (Ioi x) := by
  have hx1 : 1 < x := by linarith
  have hI3 := (integral_Ioi_inv_mul_log_pow x hx1 3 (by norm_num)).1
  have hI4 := (integral_Ioi_inv_mul_log_pow x hx1 4 (by norm_num)).1
  let dom : ℝ → ℝ := fun t =>
    (70 / 100 : ℝ) * (1 / (t * (Real.log t) ^ 3) + 1 / (t * (Real.log t) ^ 4))
  have hdom : IntegrableOn dom (Ioi x) := (hI3.add hI4).const_mul _
  refine Integrable.mono' hdom (measurable_psiErr.mul measurable_mertensK).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htx : (10 : ℝ) ^ 8 ≤ t := hx.trans ht.le
  have ht1 : 1 < t := lt_trans hx1 ht
  have htpos : 0 < t := by linarith
  have hlogt : 0 < Real.log t := Real.log_pos ht1
  have hpsi := abs_psi_sub_le_inv_log_sq htx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mertensK_pos ht1)]
  dsimp [psiErr, mertensK, dom]
  calc |Chebyshev.psi t - t| * ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2))
      ≤ ((70 / 100 : ℝ) * t / (Real.log t) ^ 2) *
          ((Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) := by gcongr
    _ = (70 / 100 : ℝ) * (1 / (t * (Real.log t) ^ 3) + 1 / (t * (Real.log t) ^ 4)) := by
      field_simp [htpos.ne', hlogt.ne']

private lemma shift_diff_bound {x v : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x)
    (hv0 : 0 < v) (hv : v ≤ 2 / 100) :
    |(∫ t in Ioi x, psiErr ((1 + v) * t) * mertensK t) -
        (1 + v) * (∫ t in Ioi x, psiErr t * mertensK t)| ≤
      (3 / 100 : ℝ) / (Real.log x) ^ 3 := by
  let lam : ℝ := 1 + v
  have hlam1 : 1 < lam := by dsimp [lam]; linarith
  have hlampos : 0 < lam := by linarith
  have hlam_le : lam ≤ 102 / 100 := by dsimp [lam]; linarith
  have hxpos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  have hx_le_lamx : x ≤ lam * x := by nlinarith
  have hlamx1 : 1 < lam * x := by nlinarith
  have hlogx18 : (18 : ℝ) < Real.log x := log_gt_18 hx
  have hlogx : 0 < Real.log x := by linarith
  let c : ℝ := Real.log lam
  have hc0 : 0 < c := Real.log_pos hlam1
  have hcv : c ≤ v := by
    have := Real.log_le_sub_one_of_pos hlampos
    dsimp [c, lam] at this ⊢
    linarith
  have hc_le : c ≤ 2 / 100 := hcv.trans hv
  -- Integrability of g(y) * K(y) on Ioi x, Ioc x (lam * x), Ioi (lam * x)
  have hInt_Ioi : IntegrableOn (fun y : ℝ => psiErr y * mertensK y) (Ioi x) :=
    integrableOn_psiErr_mul_mertensK hx
  have hInt_Ioc : IntegrableOn (fun y : ℝ => psiErr y * mertensK y) (Ioc x (lam * x)) :=
    hInt_Ioi.mono_set fun y hy => hy.1
  have hInt_tail : IntegrableOn (fun y : ℝ => psiErr y * mertensK y) (Ioi (lam * x)) :=
    hInt_Ioi.mono_set fun y hy => lt_of_le_of_lt hx_le_lamx hy
  have hsplit : (∫ y in Ioi x, psiErr y * mertensK y) =
      (∫ y in Ioc x (lam * x), psiErr y * mertensK y) +
      (∫ y in Ioi (lam * x), psiErr y * mertensK y) := by
    have hunion : Ioc x (lam * x) ∪ Ioi (lam * x) = Ioi x := Set.Ioc_union_Ioi_eq_Ioi hx_le_lamx
    have hdisj : Disjoint (Ioc x (lam * x)) (Ioi (lam * x)) :=
      Set.disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
    rw [← hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hInt_Ioc hInt_tail]
  -- Change of variables y = lam * t
  have hsubst : (∫ t in Ioi x, psiErr (lam * t) * mertensK t) =
      ∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam)) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
      (fun y : ℝ => psiErr y * mertensK (y / lam)) x hlampos
    have hsimp : (fun t : ℝ => psiErr (lam * t) * mertensK (lam * t / lam)) =
        fun t : ℝ => psiErr (lam * t) * mertensK t := by
      funext t; rw [mul_div_cancel_left₀ t hlampos.ne']
    rw [hsimp, smul_eq_mul] at hcomp
    rw [hcomp, ← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro y _
    ring
  -- Helper: on y ∈ Ioi (lam * x), log (y / lam) = log y - c and (9/10) * log y ≤ log y - c
  have hlog_shift : ∀ y ∈ Ioi (lam * x),
      Real.log (y / lam) = Real.log y - c ∧
      (18 : ℝ) < Real.log y - c ∧
      (9 / 10 : ℝ) * Real.log y ≤ Real.log y - c := by
    intro y hy
    have hypos : 0 < y := by nlinarith [hy.out]
    have hylam_gt : x < y / lam := (lt_div_iff₀ hlampos).mpr (by simpa [mul_comm] using hy)
    have heq : Real.log (y / lam) = Real.log y - c := Real.log_div hypos.ne' hlampos.ne'
    have h18 : (18 : ℝ) < Real.log y - c := by
      rw [← heq]
      exact hlogx18.trans (Real.log_lt_log hxpos hylam_gt)
    refine ⟨heq, h18, ?_⟩
    linarith
  -- Integrability of the shifted integrand on Ioi (lam * x)
  have hI3_tail := (integral_Ioi_inv_mul_log_pow (lam * x) hlamx1 3 (by norm_num)).1
  have hI4_tail := (integral_Ioi_inv_mul_log_pow (lam * x) hlamx1 4 (by norm_num)).1
  have hI5_tail := (integral_Ioi_inv_mul_log_pow (lam * x) hlamx1 5 (by norm_num)).1
  have hInt_shifted : IntegrableOn
      (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam))) (Ioi (lam * x)) := by
    let domS : ℝ → ℝ := fun y =>
      (70 / 100 : ℝ) * lam *
        ((10 / 9 : ℝ) * (1 / (y * (Real.log y) ^ 3)) +
          (100 / 81 : ℝ) * (1 / (y * (Real.log y) ^ 4)))
    have hdomS : IntegrableOn domS (Ioi (lam * x)) :=
      ((hI3_tail.const_mul _).add (hI4_tail.const_mul _)).const_mul _
    have hmeasS : AEStronglyMeasurable
        (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam)))
        (volume.restrict (Ioi (lam * x))) :=
      (measurable_psiErr.mul (measurable_const.mul
        (measurable_mertensK.comp (measurable_id.div_const lam)))).aestronglyMeasurable
    refine Integrable.mono' hdomS hmeasS ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    obtain ⟨hldiv, hl18, hl910⟩ := hlog_shift y hy
    have hypos : 0 < y := by nlinarith [hy.out]
    have hyx : (10 : ℝ) ^ 8 ≤ y := hx.trans (hx_le_lamx.trans hy.out.le)
    have hylam1 : 1 < y / lam := by
      have : x < y / lam := (lt_div_iff₀ hlampos).mpr (by simpa [mul_comm] using hy.out)
      linarith
    have hlogy : 0 < Real.log y := by linarith
    have hlyc : 0 < Real.log y - c := by linarith
    have hpsi := abs_psi_sub_le_inv_log_sq hyx
    have hK_eq : lam⁻¹ * mertensK (y / lam) =
        lam / y ^ 2 * (1 / (Real.log y - c) + 1 / (Real.log y - c) ^ 2) := by
      dsimp [mertensK]
      rw [hldiv]
      field_simp [hypos.ne', hlampos.ne', hlyc.ne']
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr hlampos) (mertensK_pos hylam1)),
      hK_eq]
    have hinv1 : 1 / (Real.log y - c) ≤ (10 / 9 : ℝ) / Real.log y := by
      rw [div_le_div_iff₀ hlyc hlogy]
      linarith
    have hinv2 : 1 / (Real.log y - c) ^ 2 ≤ (100 / 81 : ℝ) / (Real.log y) ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hlyc) (sq_pos_of_pos hlogy)]
      have hsq : ((9 / 10 : ℝ) * Real.log y) ^ 2 ≤ (Real.log y - c) ^ 2 := by gcongr
      nlinarith
    dsimp [psiErr, domS]
    calc |Chebyshev.psi y - y| * (lam / y ^ 2 * (1 / (Real.log y - c) + 1 / (Real.log y - c) ^ 2))
        ≤ ((70 / 100 : ℝ) * y / (Real.log y) ^ 2) *
            (lam / y ^ 2 * ((10 / 9 : ℝ) / Real.log y + (100 / 81 : ℝ) / (Real.log y) ^ 2)) := by
          gcongr
      _ = (70 / 100 : ℝ) * lam *
            ((10 / 9 : ℝ) * (1 / (y * (Real.log y) ^ 3)) +
              (100 / 81 : ℝ) * (1 / (y * (Real.log y) ^ 4))) := by
          field_simp [hypos.ne', hlogy.ne']
  -- Combine into endpoint shift + kernel shift
  have hdiff_eq : (∫ t in Ioi x, psiErr (lam * t) * mertensK t) -
      lam * (∫ t in Ioi x, psiErr t * mertensK t) =
      -(lam * ∫ y in Ioc x (lam * x), psiErr y * mertensK y) +
      ∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y) := by
    rw [hsubst, hsplit, mul_add]
    have hmul_tail : lam * (∫ y in Ioi (lam * x), psiErr y * mertensK y) =
        ∫ y in Ioi (lam * x), psiErr y * (lam * mertensK y) := by
      rw [← MeasureTheory.integral_const_mul]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      intro y _; ring
    rw [hmul_tail]
    have hInt_lamtail : IntegrableOn (fun y : ℝ => psiErr y * (lam * mertensK y)) (Ioi (lam * x)) := by
      have : (fun y : ℝ => psiErr y * (lam * mertensK y)) =
          fun y : ℝ => lam * (psiErr y * mertensK y) := by funext y; ring
      rw [this]
      exact hInt_tail.const_mul lam
    have hsub_int := MeasureTheory.integral_sub hInt_shifted hInt_lamtail
    have hsub_fn : (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam)) -
        psiErr y * (lam * mertensK y)) =
        fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y) := by
      funext y; ring
    rw [hsub_fn] at hsub_int
    linarith
  -- Bound piece 1: endpoint shift on Ioc x (lam * x)
  have hpiece1 : |lam * ∫ y in Ioc x (lam * x), psiErr y * mertensK y| ≤
      (2 / 100 : ℝ) / (Real.log x) ^ 3 := by
    let M : ℝ := (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) / x
    have hMnn : 0 ≤ M := by dsimp [M]; positivity
    have hleM : ∀ᵐ y ∂(volume.restrict (Ioc x (lam * x))), ‖psiErr y * mertensK y‖ ≤ M := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyx : (10 : ℝ) ^ 8 ≤ y := hx.trans hy.1.le
      have hy1 : 1 < y := lt_trans hx1 hy.1
      have hypos : 0 < y := by linarith
      have hlogy : Real.log x ≤ Real.log y := Real.log_le_log hxpos hy.1.le
      have hlogy_pos : 0 < Real.log y := by linarith
      have hpsi := abs_psi_sub_le_inv_log_sq hyx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mertensK_pos hy1)]
      dsimp [psiErr, mertensK, M]
      have h1 : |Chebyshev.psi y - y| * ((Real.log y + 1) / (y ^ 2 * (Real.log y) ^ 2)) ≤
          (70 / 100 : ℝ) * ((1 / (Real.log y) ^ 3 + 1 / (Real.log y) ^ 4) / y) := by
        calc |Chebyshev.psi y - y| * ((Real.log y + 1) / (y ^ 2 * (Real.log y) ^ 2))
            ≤ ((70 / 100 : ℝ) * y / (Real.log y) ^ 2) *
                ((Real.log y + 1) / (y ^ 2 * (Real.log y) ^ 2)) := by gcongr
          _ = (70 / 100 : ℝ) * ((1 / (Real.log y) ^ 3 + 1 / (Real.log y) ^ 4) / y) := by
              field_simp [hypos.ne', hlogy_pos.ne']
      have h2 : 1 / (Real.log y) ^ 3 + 1 / (Real.log y) ^ 4 ≤
          (19 / 18 : ℝ) / (Real.log x) ^ 3 := by
        have ha : 1 / (Real.log y) ^ 3 ≤ 1 / (Real.log x) ^ 3 :=
          one_div_le_one_div_of_le (pow_pos hlogx 3) (by gcongr)
        have hb : 1 / (Real.log y) ^ 4 ≤ 1 / (18 * (Real.log x) ^ 3) := by
          apply one_div_le_one_div_of_le (by positivity)
          have h3 : (Real.log x) ^ 3 ≤ (Real.log y) ^ 3 := by gcongr
          have h18y : 18 ≤ Real.log y := by linarith
          calc 18 * (Real.log x) ^ 3 ≤ Real.log y * (Real.log y) ^ 3 := by gcongr
            _ = (Real.log y) ^ 4 := by ring
        have hc_eq : 1 / (Real.log x) ^ 3 + 1 / (18 * (Real.log x) ^ 3) =
            (19 / 18 : ℝ) / (Real.log x) ^ 3 := by
          field_simp [hlogx.ne']; ring
        linarith
      calc |Chebyshev.psi y - y| * ((Real.log y + 1) / (y ^ 2 * (Real.log y) ^ 2))
          ≤ (70 / 100 : ℝ) * ((1 / (Real.log y) ^ 3 + 1 / (Real.log y) ^ 4) / y) := h1
        _ ≤ (70 / 100 : ℝ) * (((19 / 18 : ℝ) / (Real.log x) ^ 3) / x) := by
            gcongr; exact hy.1.le
        _ = (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) / x := by ring
    have hIoc_const : (∫ _ in Ioc x (lam * x), M) = v * (70 / 100 : ℝ) *
        ((19 / 18 : ℝ) / (Real.log x) ^ 3) := by
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by nlinarith)]
      dsimp [M, lam]
      field_simp [hxpos.ne']
      ring
    have hint_le : |∫ y in Ioc x (lam * x), psiErr y * mertensK y| ≤
        v * (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) := by
      calc |∫ y in Ioc x (lam * x), psiErr y * mertensK y|
          = ‖∫ y in Ioc x (lam * x), psiErr y * mertensK y‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y in Ioc x (lam * x), ‖psiErr y * mertensK y‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Ioc x (lam * x), M :=
            MeasureTheory.integral_mono_ae hInt_Ioc.norm
              (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hleM
        _ = v * (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) := hIoc_const
    rw [abs_mul, abs_of_pos hlampos]
    calc lam * |∫ y in Ioc x (lam * x), psiErr y * mertensK y|
        ≤ (102 / 100 : ℝ) * ((2 / 100 : ℝ) * (70 / 100 : ℝ) *
            ((19 / 18 : ℝ) / (Real.log x) ^ 3)) := by
          gcongr
          calc |∫ y in Ioc x (lam * x), psiErr y * mertensK y|
              ≤ v * (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) := hint_le
            _ ≤ (2 / 100 : ℝ) * (70 / 100 : ℝ) * ((19 / 18 : ℝ) / (Real.log x) ^ 3) := by gcongr
      _ = ((102 / 100 : ℝ) * (2 / 100) * (70 / 100) * (19 / 18)) / (Real.log x) ^ 3 := by ring
      _ ≤ (2 / 100 : ℝ) / (Real.log x) ^ 3 := by gcongr; norm_num
  -- Bound piece 2: kernel shift on Ioi (lam * x)
  have hpiece2 : |∫ y in Ioi (lam * x),
      psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)| ≤
      (1 / 100 : ℝ) / (Real.log x) ^ 3 := by
    let domK : ℝ → ℝ := fun y =>
      (102 / 100 : ℝ) * (70 / 100 : ℝ) *
        ((1 / 45 : ℝ) * (1 / (y * (Real.log y) ^ 4)) +
          (4 / 81 : ℝ) * (1 / (y * (Real.log y) ^ 5)))
    have hdomK_int : IntegrableOn domK (Ioi (lam * x)) :=
      ((hI4_tail.const_mul _).add (hI5_tail.const_mul _)).const_mul _
    have hInt_diff : IntegrableOn
        (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y))
        (Ioi (lam * x)) := by
      have h1 : IntegrableOn (fun y : ℝ => psiErr y * (lam * mertensK y)) (Ioi (lam * x)) := by
        have : (fun y : ℝ => psiErr y * (lam * mertensK y)) =
            fun y : ℝ => lam * (psiErr y * mertensK y) := by funext y; ring
        rw [this]
        exact hInt_tail.const_mul lam
      have h2 := hInt_shifted.sub h1
      have heq : (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)) =
          (fun y : ℝ => psiErr y * (lam⁻¹ * mertensK (y / lam))) -
            (fun y : ℝ => psiErr y * (lam * mertensK y)) := by
        funext y; simp only [Pi.sub_apply]; ring
      rw [heq]
      exact h2
    have hle_domK : ∀ᵐ y ∂(volume.restrict (Ioi (lam * x))),
        ‖psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)‖ ≤ domK y := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      obtain ⟨hldiv, hl18, hl910⟩ := hlog_shift y hy
      have hypos : 0 < y := by nlinarith [hy.out]
      have hyx : (10 : ℝ) ^ 8 ≤ y := hx.trans (hx_le_lamx.trans hy.out.le)
      have hlogy : 0 < Real.log y := by linarith
      have hlyc : 0 < Real.log y - c := by linarith
      have hpsi := abs_psi_sub_le_inv_log_sq hyx
      have hker_eq : lam⁻¹ * mertensK (y / lam) - lam * mertensK y =
          lam / y ^ 2 *
            ((1 / (Real.log y - c) - 1 / Real.log y) +
              (1 / (Real.log y - c) ^ 2 - 1 / (Real.log y) ^ 2)) := by
        dsimp [mertensK]
        rw [hldiv]
        field_simp [hypos.ne', hlampos.ne', hlogy.ne', hlyc.ne']
        ring
      have hdiff1_nn : 0 ≤ 1 / (Real.log y - c) - 1 / Real.log y := by
        have : 1 / Real.log y ≤ 1 / (Real.log y - c) :=
          one_div_le_one_div_of_le hlyc (by linarith)
        linarith
      have hdiff2_nn : 0 ≤ 1 / (Real.log y - c) ^ 2 - 1 / (Real.log y) ^ 2 := by
        have : 1 / (Real.log y) ^ 2 ≤ 1 / (Real.log y - c) ^ 2 :=
          one_div_le_one_div_of_le (sq_pos_of_pos hlyc) (by nlinarith)
        linarith
      have hdiff1_le : 1 / (Real.log y - c) - 1 / Real.log y ≤
          (1 / 45 : ℝ) / (Real.log y) ^ 2 := by
        have heq : 1 / (Real.log y - c) - 1 / Real.log y = c / ((Real.log y - c) * Real.log y) := by
          field_simp [hlyc.ne', hlogy.ne']; ring
        rw [heq, div_le_div_iff₀ (mul_pos hlyc hlogy) (sq_pos_of_pos hlogy)]
        nlinarith
      have hdiff2_le : 1 / (Real.log y - c) ^ 2 - 1 / (Real.log y) ^ 2 ≤
          (4 / 81 : ℝ) / (Real.log y) ^ 3 := by
        have heq : 1 / (Real.log y - c) ^ 2 - 1 / (Real.log y) ^ 2 =
            c * (2 * Real.log y - c) / ((Real.log y - c) ^ 2 * (Real.log y) ^ 2) := by
          field_simp [hlyc.ne', hlogy.ne']; ring
        rw [heq, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hlyc) (sq_pos_of_pos hlogy))
          (pow_pos hlogy 3)]
        have hsq : (81 / 100 : ℝ) * (Real.log y) ^ 2 ≤ (Real.log y - c) ^ 2 := by
          have : ((9 / 10 : ℝ) * Real.log y) ^ 2 ≤ (Real.log y - c) ^ 2 := by gcongr
          linarith
        have hnum : c * (2 * Real.log y - c) ≤ (4 / 100 : ℝ) * Real.log y := by nlinarith
        calc c * (2 * Real.log y - c) * (Real.log y) ^ 3
            ≤ ((4 / 100 : ℝ) * Real.log y) * (Real.log y) ^ 3 := by gcongr
          _ = (4 / 81 : ℝ) * ((81 / 100 : ℝ) * (Real.log y) ^ 2 * (Real.log y) ^ 2) := by ring
          _ ≤ (4 / 81 : ℝ) * ((Real.log y - c) ^ 2 * (Real.log y) ^ 2) := by gcongr
      rw [Real.norm_eq_abs, abs_mul, hker_eq,
        abs_of_nonneg (mul_nonneg (by positivity) (add_nonneg hdiff1_nn hdiff2_nn))]
      dsimp [psiErr, domK]
      calc |Chebyshev.psi y - y| * (lam / y ^ 2 *
              ((1 / (Real.log y - c) - 1 / Real.log y) +
                (1 / (Real.log y - c) ^ 2 - 1 / (Real.log y) ^ 2)))
          ≤ ((70 / 100 : ℝ) * y / (Real.log y) ^ 2) * ((102 / 100 : ℝ) / y ^ 2 *
              ((1 / 45 : ℝ) / (Real.log y) ^ 2 + (4 / 81 : ℝ) / (Real.log y) ^ 3)) := by
            gcongr
        _ = (102 / 100 : ℝ) * (70 / 100 : ℝ) *
              ((1 / 45 : ℝ) * (1 / (y * (Real.log y) ^ 4)) +
                (4 / 81 : ℝ) * (1 / (y * (Real.log y) ^ 5))) := by
            field_simp [hypos.ne', hlogy.ne']
    have hdomK_val : (∫ y in Ioi (lam * x), domK y) ≤ (1 / 100 : ℝ) / (Real.log x) ^ 3 := by
      have h4 : (∫ y in Ioi (lam * x), 1 / (y * (Real.log y) ^ 4)) =
          1 / (3 * (Real.log (lam * x)) ^ 3) := by
        simpa using (integral_Ioi_inv_mul_log_pow (lam * x) hlamx1 4 (by norm_num)).2
      have h5 : (∫ y in Ioi (lam * x), 1 / (y * (Real.log y) ^ 5)) =
          1 / (4 * (Real.log (lam * x)) ^ 4) := by
        simpa using (integral_Ioi_inv_mul_log_pow (lam * x) hlamx1 5 (by norm_num)).2
      dsimp [domK]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hI4_tail.const_mul _) (hI5_tail.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, h4, h5]
      have hlog_le : Real.log x ≤ Real.log (lam * x) := Real.log_le_log hxpos hx_le_lamx
      have hlog_lamx : 0 < Real.log (lam * x) := by linarith
      have hpow3 : 1 / (3 * (Real.log (lam * x)) ^ 3) ≤ 1 / (3 * (Real.log x) ^ 3) :=
        one_div_le_one_div_of_le (by positivity) (by gcongr)
      have hpow4 : 1 / (4 * (Real.log (lam * x)) ^ 4) ≤ 1 / (72 * (Real.log x) ^ 3) := by
        apply one_div_le_one_div_of_le (by positivity)
        have h3 : (Real.log x) ^ 3 ≤ (Real.log (lam * x)) ^ 3 := by gcongr
        have h18y : 18 ≤ Real.log (lam * x) := by linarith
        calc 72 * (Real.log x) ^ 3 = 4 * (18 * (Real.log x) ^ 3) := by ring
          _ ≤ 4 * (Real.log (lam * x) * (Real.log (lam * x)) ^ 3) := by gcongr
          _ = 4 * (Real.log (lam * x)) ^ 4 := by ring
      calc (102 / 100 : ℝ) * (70 / 100 : ℝ) *
            ((1 / 45 : ℝ) * (1 / (3 * (Real.log (lam * x)) ^ 3)) +
              (4 / 81 : ℝ) * (1 / (4 * (Real.log (lam * x)) ^ 4)))
          ≤ (102 / 100 : ℝ) * (70 / 100 : ℝ) *
              ((1 / 45 : ℝ) * (1 / (3 * (Real.log x) ^ 3)) +
                (4 / 81 : ℝ) * (1 / (72 * (Real.log x) ^ 3))) := by gcongr
        _ = ((102 / 100 : ℝ) * (70 / 100) * (1 / 135 + 4 / (81 * 72))) / (Real.log x) ^ 3 := by ring
        _ ≤ (1 / 100 : ℝ) / (Real.log x) ^ 3 := by gcongr; norm_num
    calc |∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)|
        = ‖∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ y in Ioi (lam * x), ‖psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ y in Ioi (lam * x), domK y :=
          MeasureTheory.integral_mono_ae hInt_diff.norm hdomK_int hle_domK
      _ ≤ (1 / 100 : ℝ) / (Real.log x) ^ 3 := hdomK_val
  rw [hdiff_eq]
  calc |-(lam * ∫ y in Ioc x (lam * x), psiErr y * mertensK y) +
          ∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)|
      ≤ |-(lam * ∫ y in Ioc x (lam * x), psiErr y * mertensK y)| +
          |∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)| :=
        abs_add_le _ _
    _ = |lam * ∫ y in Ioc x (lam * x), psiErr y * mertensK y| +
          |∫ y in Ioi (lam * x), psiErr y * (lam⁻¹ * mertensK (y / lam) - lam * mertensK y)| := by
        rw [abs_neg]
    _ ≤ (2 / 100 : ℝ) / (Real.log x) ^ 3 + (1 / 100 : ℝ) / (Real.log x) ^ 3 := by linarith
    _ = (3 / 100 : ℝ) / (Real.log x) ^ 3 := by ring

/-! ### Step 8: Fubini-smoothed bound on the ψ Mertens tail integral -/

private lemma psi_tail_integral_bound {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    |∫ t in Ioi x, psiErr t * mertensK t| ≤ (277 / 100 : ℝ) / (Real.log x) ^ 3 := by
  let δ : ℝ := 1 / 100
  have hδpos : 0 < δ := by dsimp [δ]; norm_num
  have hxpos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let u : ℝ := Real.log x
  have hu18 : 18 < u := log_gt_18 hx
  have hupos : 0 < u := by linarith
  have hexpu : Real.exp u = x := Real.exp_log hxpos
  have hx_rpow_eq : ∀ r : ℝ, x ^ r = Real.exp (r * u) := by
    intro r
    rw [← hexpu, ← Real.exp_mul]
    congr 1; ring
  let ν : Measure ℝ := volume.restrict (Ioi x)
  let μ₀ : Measure ℝ := volume.restrict (Ioc 0 δ)
  let μ : Measure (ℝ × ℝ) := μ₀.prod μ₀
  have hμ₀_fin : IsFiniteMeasure μ₀ :=
    ⟨by dsimp [μ₀]; rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμ_fin : IsFiniteMeasure μ := inferInstance
  have hμ_real : μ.real univ = δ ^ 2 := by
    dsimp [μ, μ₀]
    rw [Measure.real_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδpos.le, sq]
  let F : ℝ × (ℝ × ℝ) → ℝ := fun p => psiErr ((1 + p.2.1 + p.2.2) * p.1) * mertensK p.1
  have hF_meas : Measurable F := by
    dsimp [F]
    exact (measurable_psiErr.comp (((measurable_const.add (measurable_fst.comp measurable_snd)).add
      (measurable_snd.comp measurable_snd)).mul measurable_fst)).mul
      (measurable_mertensK.comp measurable_fst)
  -- Dominate F on ν.prod μ
  have hI3 := (integral_Ioi_inv_mul_log_pow x hx1 3 (by norm_num)).1
  have hI4 := (integral_Ioi_inv_mul_log_pow x hx1 4 (by norm_num)).1
  let domF : ℝ → ℝ := fun t =>
    (70 / 100 : ℝ) * (102 / 100 : ℝ) * (1 / (t * (Real.log t) ^ 3) + 1 / (t * (Real.log t) ^ 4))
  have hdomF_int : Integrable domF ν := (hI3.add hI4).const_mul _
  have hdom_prod : Integrable (fun p : ℝ × (ℝ × ℝ) => domF p.1 * (1 : ℝ)) (ν.prod μ) :=
    hdomF_int.mul_prod (integrable_const (1 : ℝ))
  have hprod_eq : ν.prod μ =
      (volume.prod (volume.prod volume)).restrict ((Ioi x) ×ˢ ((Ioc 0 δ) ×ˢ (Ioc 0 δ))) := by
    dsimp [ν, μ, μ₀]
    rw [Measure.prod_restrict, Measure.prod_restrict]
  have hF_le : ∀ p ∈ (Ioi x) ×ˢ ((Ioc 0 δ) ×ˢ (Ioc 0 δ)), ‖F p‖ ≤ domF p.1 * 1 := by
    intro p hp
    have ht : x < p.1 := hp.1
    have hu1 : p.2.1 ∈ Ioc 0 δ := hp.2.1
    have hu2 : p.2.2 ∈ Ioc 0 δ := hp.2.2
    have hlam1 : 1 ≤ 1 + p.2.1 + p.2.2 := by linarith [hu1.1, hu2.1]
    have hlam_le : 1 + p.2.1 + p.2.2 ≤ 102 / 100 := by dsimp [δ] at hu1 hu2; linarith [hu1.2, hu2.2]
    have ht1 : 1 < p.1 := lt_trans hx1 ht
    have htpos : 0 < p.1 := by linarith
    have hlogt : 0 < Real.log p.1 := Real.log_pos ht1
    have harg_ge : p.1 ≤ (1 + p.2.1 + p.2.2) * p.1 := by nlinarith
    have harg_1e8 : (10 : ℝ) ^ 8 ≤ (1 + p.2.1 + p.2.2) * p.1 := (hx.trans ht.le).trans harg_ge
    have hlog_ge : Real.log p.1 ≤ Real.log ((1 + p.2.1 + p.2.2) * p.1) :=
      Real.log_le_log htpos harg_ge
    have hpsi := abs_psi_sub_le_inv_log_sq harg_1e8
    rw [mul_one, Real.norm_eq_abs, abs_mul, abs_of_pos (mertensK_pos ht1)]
    dsimp [F, psiErr, mertensK, domF]
    calc |Chebyshev.psi ((1 + p.2.1 + p.2.2) * p.1) - (1 + p.2.1 + p.2.2) * p.1| *
          ((Real.log p.1 + 1) / (p.1 ^ 2 * (Real.log p.1) ^ 2))
        ≤ ((70 / 100 : ℝ) * ((1 + p.2.1 + p.2.2) * p.1) /
            (Real.log ((1 + p.2.1 + p.2.2) * p.1)) ^ 2) *
            ((Real.log p.1 + 1) / (p.1 ^ 2 * (Real.log p.1) ^ 2)) := by gcongr
      _ ≤ ((70 / 100 : ℝ) * ((102 / 100 : ℝ) * p.1) / (Real.log p.1) ^ 2) *
            ((Real.log p.1 + 1) / (p.1 ^ 2 * (Real.log p.1) ^ 2)) := by gcongr
      _ = (70 / 100 : ℝ) * (102 / 100 : ℝ) *
            (1 / (p.1 * (Real.log p.1) ^ 3) + 1 / (p.1 * (Real.log p.1) ^ 4)) := by
          field_simp [htpos.ne', hlogt.ne']
  have hF_int : Integrable F (ν.prod μ) := by
    refine Integrable.mono' hdom_prod hF_meas.aestronglyMeasurable ?_
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem
      (measurableSet_Ioi.prod (measurableSet_Ioc.prod measurableSet_Ioc))] with p hp
    exact hF_le p hp
  -- Relate H(t) = (doubleBoxAverage ψ t (δt) - (t + δt)) * K(t) to (1/δ²) ∫ u, F (t, u) ∂μ
  let H : ℝ → ℝ := fun t =>
    (doubleBoxAverage Chebyshev.psi t (δ * t) - (t + δ * t)) * mertensK t
  have hH_eq : ∀ t ∈ Ioi x, H t = (1 / δ ^ 2) * ∫ u, F (t, u) ∂μ := by
    intro t ht
    have htpos : 0 < t := lt_trans hxpos ht
    have hFu_int : Integrable (fun u : ℝ × ℝ => F (t, u)) μ := by
      have hmeas_u : Measurable (fun u : ℝ × ℝ => F (t, u)) :=
        hF_meas.comp (measurable_const.prodMk measurable_id)
      refine Integrable.mono' (integrable_const (domF t * 1)) hmeas_u.aestronglyMeasurable ?_
      have hμ_eq : μ = (volume.prod volume).restrict ((Ioc 0 δ) ×ˢ (Ioc 0 δ)) := by
        dsimp [μ, μ₀]; rw [Measure.prod_restrict]
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with u hu
      exact hF_le (t, u) ⟨ht, hu⟩
    have hprod_u : (∫ u, F (t, u) ∂μ) =
        ∫ u₁, (∫ u₂, F (t, (u₁, u₂)) ∂μ₀) ∂μ₀ :=
      MeasureTheory.integral_prod (fun u => F (t, u)) hFu_int
    dsimp [H]
    rw [doubleBoxAverage_psiErr_eq t δ htpos hδpos, hprod_u]
    have hmove : ((1 / δ ^ 2) * ∫ u₁ in Ioc 0 δ, ∫ u₂ in Ioc 0 δ,
        psiErr ((1 + u₁ + u₂) * t)) * mertensK t =
        (1 / δ ^ 2) * ∫ u₁, (∫ u₂, F (t, (u₁, u₂)) ∂μ₀) ∂μ₀ := by
      rw [mul_assoc, ← MeasureTheory.integral_mul_const]
      congr 1
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro u₁ _
      dsimp only
      rw [← MeasureTheory.integral_mul_const]
    exact hmove
  -- Integrability of H on ν (from hF_int.integral_prod_left!) and Fubini swap
  have hF_left : Integrable (fun t : ℝ => ∫ u, F (t, u) ∂μ) ν := hF_int.integral_prod_left
  have hH_int : Integrable H ν := by
    refine (hF_left.const_mul (1 / δ ^ 2)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hH_eq t ht).symm
  have hS_fubini : (∫ t, H t ∂ν) = (1 / δ ^ 2) * ∫ u, (∫ t, F (t, u) ∂ν) ∂μ := by
    calc (∫ t, H t ∂ν)
        = ∫ t, (1 / δ ^ 2) * (∫ u, F (t, u) ∂μ) ∂ν :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hH_eq
      _ = (1 / δ ^ 2) * ∫ t, (∫ u, F (t, u) ∂μ) ∂ν := MeasureTheory.integral_const_mul _ _
      _ = (1 / δ ^ 2) * ∫ u, (∫ t, F (t, u) ∂ν) ∂μ := by
          congr 1
          exact MeasureTheory.integral_integral_swap (f := fun t u => F (t, u)) hF_int
  -- Bound |S| = |∫ t, H t ∂ν| ≤ (274 / 100) / u^3 via smoothed_zero_sum_bound
  have hS_bound : |∫ t, H t ∂ν| ≤ (274 / 100 : ℝ) / u ^ 3 := by
    have hfac_half : (102 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 101 / 100 := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hfac_238 : (102 / 100 : ℝ) ^ (23 / 8 : ℝ) ≤ 1062 / 1000 := by
      calc (102 / 100 : ℝ) ^ (23 / 8 : ℝ)
          ≤ (102 / 100 : ℝ) ^ ((3 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (102 / 100 : ℝ) ^ (3 : ℕ) := Real.rpow_natCast _ 3
        _ ≤ 1062 / 1000 := by norm_num
    have hfac_32 : (102 / 100 : ℝ) ^ (3 / 2 : ℝ) ≤ 1041 / 1000 := by
      calc (102 / 100 : ℝ) ^ (3 / 2 : ℝ)
          ≤ (102 / 100 : ℝ) ^ ((2 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = (102 / 100 : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
        _ ≤ 1041 / 1000 := by norm_num
    let C : ℝ := (19 / 18 : ℝ) / u
    have hCpos : 0 < C := by dsimp [C]; positivity
    let domS : ℝ → ℝ := fun t =>
      C * (2 * t ^ (-2 : ℝ) + (3232 / 100 : ℝ) * t ^ (-3 / 2 : ℝ) +
        (7 / 10 ^ 6 : ℝ) * t ^ (-9 / 8 : ℝ) + 5330000 * t ^ (-5 / 2 : ℝ))
    have hIp1 := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := x) (by norm_num) hxpos
    have hIp2 := integrableOn_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := x) (by norm_num) hxpos
    have hIp3 := integrableOn_Ioi_rpow_of_lt (a := (-9 / 8 : ℝ)) (c := x) (by norm_num) hxpos
    have hIp4 := integrableOn_Ioi_rpow_of_lt (a := (-5 / 2 : ℝ)) (c := x) (by norm_num) hxpos
    have hI1c : IntegrableOn (fun t : ℝ => 2 * t ^ (-2 : ℝ)) (Ioi x) := hIp1.const_mul _
    have hI2c : IntegrableOn (fun t : ℝ => (3232 / 100 : ℝ) * t ^ (-3 / 2 : ℝ)) (Ioi x) :=
      hIp2.const_mul _
    have hI3c : IntegrableOn (fun t : ℝ => (7 / 10 ^ 6 : ℝ) * t ^ (-9 / 8 : ℝ)) (Ioi x) :=
      hIp3.const_mul _
    have hI4c : IntegrableOn (fun t : ℝ => (5330000 : ℝ) * t ^ (-5 / 2 : ℝ)) (Ioi x) :=
      hIp4.const_mul _
    have hI12 : IntegrableOn
        (fun t : ℝ => 2 * t ^ (-2 : ℝ) + (3232 / 100 : ℝ) * t ^ (-3 / 2 : ℝ)) (Ioi x) :=
      hI1c.add hI2c
    have hI123 : IntegrableOn
        (fun t : ℝ => 2 * t ^ (-2 : ℝ) + (3232 / 100 : ℝ) * t ^ (-3 / 2 : ℝ) +
          (7 / 10 ^ 6 : ℝ) * t ^ (-9 / 8 : ℝ)) (Ioi x) :=
      hI12.add hI3c
    have hdomS_int : Integrable domS ν := (hI123.add hI4c).const_mul C
    have hH_le_domS : ∀ᵐ t ∂ν, ‖H t‖ ≤ domS t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := lt_trans hx1 ht
      have htpos : 0 < t := by linarith
      let z : ℝ := (102 / 100 : ℝ) * t
      have hmain := doubleBoxAverage_psi_error_zero_sum t (δ * t) ht1.le (mul_pos hδpos htpos)
      have hzero := smoothed_zero_sum_bound t (δ * t) z ht1.le (mul_pos hδpos htpos)
        (by dsimp [z, δ]; linarith)
      have hz_rpow : ∀ r : ℝ, z ^ r = (102 / 100 : ℝ) ^ r * t ^ r := fun r =>
        Real.mul_rpow (by norm_num) htpos.le
      have ht2_rpow : t ^ (2 : ℝ) = t ^ (2 : ℕ) := Real.rpow_natCast t 2
      have hterm1 : 32 * z ^ (1 / 2 : ℝ) ≤ (3232 / 100 : ℝ) * t ^ (1 / 2 : ℝ) := by
        rw [hz_rpow]
        have : 32 * (102 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 3232 / 100 := by
          calc 32 * (102 / 100 : ℝ) ^ (1 / 2 : ℝ) ≤ 32 * (101 / 100 : ℝ) := by gcongr
            _ = 3232 / 100 := by norm_num
        calc 32 * ((102 / 100 : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 2 : ℝ))
            = (32 * (102 / 100 : ℝ) ^ (1 / 2 : ℝ)) * t ^ (1 / 2 : ℝ) := by ring
          _ ≤ (3232 / 100 : ℝ) * t ^ (1 / 2 : ℝ) := by gcongr
      have hterm2 : 4 * (164 / 10 ^ 12 : ℝ) * z ^ (23 / 8 : ℝ) / (δ * t) ^ 2 ≤
          (7 / 10 ^ 6 : ℝ) * t ^ (7 / 8 : ℝ) := by
        rw [hz_rpow, mul_pow, ← ht2_rpow]
        have hdiv : t ^ (23 / 8 : ℝ) / t ^ (2 : ℝ) = t ^ (7 / 8 : ℝ) := by
          rw [← Real.rpow_sub htpos]; norm_num
        have hrearr : 4 * (164 / 10 ^ 12 : ℝ) * ((102 / 100 : ℝ) ^ (23 / 8 : ℝ) * t ^ (23 / 8 : ℝ)) /
            (δ ^ 2 * t ^ (2 : ℝ)) =
            (4 * (164 / 10 ^ 12 : ℝ) * (102 / 100 : ℝ) ^ (23 / 8 : ℝ) / δ ^ 2) *
              (t ^ (23 / 8 : ℝ) / t ^ (2 : ℝ)) := by ring
        rw [hrearr, hdiv]
        have hcoeff : 4 * (164 / 10 ^ 12 : ℝ) * (102 / 100 : ℝ) ^ (23 / 8 : ℝ) / δ ^ 2 ≤
            7 / 10 ^ 6 := by
          calc 4 * (164 / 10 ^ 12 : ℝ) * (102 / 100 : ℝ) ^ (23 / 8 : ℝ) / δ ^ 2
              ≤ 4 * (164 / 10 ^ 12 : ℝ) * (1062 / 1000 : ℝ) / δ ^ 2 := by gcongr
            _ ≤ 7 / 10 ^ 6 := by dsimp [δ]; norm_num
        gcongr
      have hterm3 : 512 * (t + 2 * (δ * t)) ^ (3 / 2 : ℝ) / (δ * t) ^ 2 ≤
          5330000 * t ^ (-1 / 2 : ℝ) := by
        have hzeq : t + 2 * (δ * t) = z := by dsimp [z, δ]; ring
        rw [hzeq, hz_rpow, mul_pow, ← ht2_rpow]
        have hdiv : t ^ (3 / 2 : ℝ) / t ^ (2 : ℝ) = t ^ (-1 / 2 : ℝ) := by
          rw [← Real.rpow_sub htpos]; norm_num
        have hrearr : 512 * ((102 / 100 : ℝ) ^ (3 / 2 : ℝ) * t ^ (3 / 2 : ℝ)) /
            (δ ^ 2 * t ^ (2 : ℝ)) =
            (512 * (102 / 100 : ℝ) ^ (3 / 2 : ℝ) / δ ^ 2) *
              (t ^ (3 / 2 : ℝ) / t ^ (2 : ℝ)) := by ring
        rw [hrearr, hdiv]
        have hcoeff : 512 * (102 / 100 : ℝ) ^ (3 / 2 : ℝ) / δ ^ 2 ≤ 5330000 := by
          calc 512 * (102 / 100 : ℝ) ^ (3 / 2 : ℝ) / δ ^ 2
              ≤ 512 * (1041 / 1000 : ℝ) / δ ^ 2 := by gcongr
            _ ≤ 5330000 := by dsimp [δ]; norm_num
        gcongr
      have herr : |doubleBoxAverage Chebyshev.psi t (δ * t) - (t + δ * t)| ≤
          2 + (3232 / 100 : ℝ) * t ^ (1 / 2 : ℝ) +
            (7 / 10 ^ 6 : ℝ) * t ^ (7 / 8 : ℝ) + 5330000 * t ^ (-1 / 2 : ℝ) := by
        linarith
      have hK_le := mertensK_le_inv_sq hx ht
      have hK_nn : 0 ≤ mertensK t := (mertensK_pos ht1).le
      rw [Real.norm_eq_abs]
      dsimp [H, domS, C, u]
      rw [abs_mul, abs_of_pos (mertensK_pos ht1)]
      have hm1 : t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ) = t ^ (-3 / 2 : ℝ) := by
        rw [← Real.rpow_add htpos]; norm_num
      have hm2 : t ^ (7 / 8 : ℝ) * t ^ (-2 : ℝ) = t ^ (-9 / 8 : ℝ) := by
        rw [← Real.rpow_add htpos]; norm_num
      have hm3 : t ^ (-1 / 2 : ℝ) * t ^ (-2 : ℝ) = t ^ (-5 / 2 : ℝ) := by
        rw [← Real.rpow_add htpos]; norm_num
      calc |doubleBoxAverage Chebyshev.psi t (δ * t) - (t + δ * t)| * mertensK t
          ≤ (2 + (3232 / 100 : ℝ) * t ^ (1 / 2 : ℝ) +
              (7 / 10 ^ 6 : ℝ) * t ^ (7 / 8 : ℝ) + 5330000 * t ^ (-1 / 2 : ℝ)) *
              (((19 / 18 : ℝ) / Real.log x) * t ^ (-2 : ℝ)) := by gcongr
        _ = ((19 / 18 : ℝ) / Real.log x) *
              (2 * t ^ (-2 : ℝ) + (3232 / 100 : ℝ) * (t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ)) +
                (7 / 10 ^ 6 : ℝ) * (t ^ (7 / 8 : ℝ) * t ^ (-2 : ℝ)) +
                5330000 * (t ^ (-1 / 2 : ℝ) * t ^ (-2 : ℝ))) := by ring
        _ = ((19 / 18 : ℝ) / Real.log x) *
              (2 * t ^ (-2 : ℝ) + (3232 / 100 : ℝ) * t ^ (-3 / 2 : ℝ) +
                (7 / 10 ^ 6 : ℝ) * t ^ (-9 / 8 : ℝ) + 5330000 * t ^ (-5 / 2 : ℝ)) := by
            rw [hm1, hm2, hm3]
    have hdomS_val : (∫ t, domS t ∂ν) ≤ (274 / 100 : ℝ) / u ^ 3 := by
      have hv1 : (∫ t in Ioi x, t ^ (-2 : ℝ)) = Real.exp (-u / 2) * Real.exp (-u / 2) := by
        rw [integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := x) (by norm_num) hxpos,
          show (-2 : ℝ) + 1 = -1 by norm_num, hx_rpow_eq (-1), ← Real.exp_add]
        have : (-1 : ℝ) * u = -u / 2 + -u / 2 := by ring
        rw [this]; ring
      have hv2 : (∫ t in Ioi x, t ^ (-3 / 2 : ℝ)) = 2 * Real.exp (-u / 2) := by
        rw [integral_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := x) (by norm_num) hxpos,
          show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num, hx_rpow_eq (-1 / 2)]
        have : (-1 / 2 : ℝ) * u = -u / 2 := by ring
        rw [this]; ring
      have hv3 : (∫ t in Ioi x, t ^ (-9 / 8 : ℝ)) = 8 * Real.exp (-u / 8) := by
        rw [integral_Ioi_rpow_of_lt (a := (-9 / 8 : ℝ)) (c := x) (by norm_num) hxpos,
          show (-9 / 8 : ℝ) + 1 = -1 / 8 by norm_num, hx_rpow_eq (-1 / 8)]
        have : (-1 / 8 : ℝ) * u = -u / 8 := by ring
        rw [this]; ring
      have hv4 : (∫ t in Ioi x, t ^ (-5 / 2 : ℝ)) =
          (2 / 3 : ℝ) * (Real.exp (-u / 2) * Real.exp (-u / 2) * Real.exp (-u / 2)) := by
        rw [integral_Ioi_rpow_of_lt (a := (-5 / 2 : ℝ)) (c := x) (by norm_num) hxpos,
          show (-5 / 2 : ℝ) + 1 = -3 / 2 by norm_num, hx_rpow_eq (-3 / 2),
          ← Real.exp_add, ← Real.exp_add]
        have : (-3 / 2 : ℝ) * u = -u / 2 + -u / 2 + -u / 2 := by ring
        rw [this]; ring
      dsimp [ν, domS]
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add hI123 hI4c,
        MeasureTheory.integral_add hI12 hI3c,
        MeasureTheory.integral_add hI1c hI2c,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
        hv1, hv2, hv3, hv4]
      have hhalf_le : Real.exp (-u / 2) ≤ 1 / 8103 := by
        have hle : -u / 2 ≤ -9 := by linarith
        calc Real.exp (-u / 2) ≤ Real.exp (-9 : ℝ) := Real.exp_le_exp.mpr hle
          _ = (Real.exp 9)⁻¹ := Real.exp_neg 9
          _ ≤ (8103 : ℝ)⁻¹ := by gcongr; exact exp_9_ge
          _ = 1 / 8103 := by norm_num
      have hdec_half := u_sq_mul_exp_neg_half_le_18 u hu18.le
      have hdec_eighth := u_sq_mul_exp_neg_div_8_le u hupos.le
      dsimp [C]
      rw [le_div_iff₀ (pow_pos hupos 3)]
      have hrearr : (19 / 18 : ℝ) / u *
          (2 * (Real.exp (-u / 2) * Real.exp (-u / 2)) +
            (3232 / 100 : ℝ) * (2 * Real.exp (-u / 2)) +
            (7 / 10 ^ 6 : ℝ) * (8 * Real.exp (-u / 8)) +
            5330000 * ((2 / 3 : ℝ) * (Real.exp (-u / 2) * Real.exp (-u / 2) * Real.exp (-u / 2)))) *
          u ^ 3 =
          (19 / 18 : ℝ) *
            (2 * Real.exp (-u / 2) * (u ^ 2 * Real.exp (-u / 2)) +
              (6464 / 100 : ℝ) * (u ^ 2 * Real.exp (-u / 2)) +
              (56 / 10 ^ 6 : ℝ) * (u ^ 2 * Real.exp (-u / 8)) +
              (10660000 / 3 : ℝ) * (Real.exp (-u / 2) * Real.exp (-u / 2)) *
                (u ^ 2 * Real.exp (-u / 2))) := by
        field_simp [hupos.ne']
        ring
      rw [hrearr]
      calc (19 / 18 : ℝ) *
            (2 * Real.exp (-u / 2) * (u ^ 2 * Real.exp (-u / 2)) +
              (6464 / 100 : ℝ) * (u ^ 2 * Real.exp (-u / 2)) +
              (56 / 10 ^ 6 : ℝ) * (u ^ 2 * Real.exp (-u / 8)) +
              (10660000 / 3 : ℝ) * (Real.exp (-u / 2) * Real.exp (-u / 2)) *
                (u ^ 2 * Real.exp (-u / 2)))
          ≤ (19 / 18 : ℝ) *
            (2 * (1 / 8103 : ℝ) * (4 / 100 : ℝ) +
              (6464 / 100 : ℝ) * (4 / 100 : ℝ) +
              (56 / 10 ^ 6 : ℝ) * 35 +
              (10660000 / 3 : ℝ) * ((1 / 8103 : ℝ) * (1 / 8103 : ℝ)) * (4 / 100 : ℝ)) := by
            gcongr
        _ ≤ 274 / 100 := by norm_num
    calc |∫ t, H t ∂ν| = ‖∫ t, H t ∂ν‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t, ‖H t‖ ∂ν := MeasureTheory.norm_integral_le_integral_norm H
      _ ≤ ∫ t, domS t ∂ν := MeasureTheory.integral_mono_ae hH_int.norm hdomS_int hH_le_domS
      _ ≤ (274 / 100 : ℝ) / u ^ 3 := hdomS_val
  -- Conclude |I| ≤ |S| + (3/100)/u^3 via averaging lam(u) = 1 + u.1 + u.2 over μ
  let I : ℝ := ∫ t, psiErr t * mertensK t ∂ν
  let lam_fn : ℝ × ℝ → ℝ := fun p => 1 + p.1 + p.2
  have hlam_int : Integrable lam_fn μ := by
    have hcont : Continuous lam_fn := by dsimp [lam_fn]; fun_prop
    refine Integrable.mono' (integrable_const (2 : ℝ)) hcont.aestronglyMeasurable ?_
    have hμ_eq : μ = (volume.prod volume).restrict ((Ioc 0 δ) ×ˢ (Ioc 0 δ)) := by
      dsimp [μ, μ₀]; rw [Measure.prod_restrict]
    rw [hμ_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
    rw [Real.norm_eq_abs]
    dsimp [lam_fn, δ] at hp ⊢
    rw [abs_of_pos (by linarith [hp.1.1, hp.2.1])]
    linarith [hp.1.2, hp.2.2]
  let c_avg : ℝ := (1 / δ ^ 2) * ∫ p, lam_fn p ∂μ
  have hc_ge1 : 1 ≤ c_avg := by
    have hle : (∫ _, (1 : ℝ) ∂μ) ≤ ∫ p, lam_fn p ∂μ := by
      refine MeasureTheory.integral_mono_ae (integrable_const 1) hlam_int ?_
      have hμ_eq : μ = (volume.prod volume).restrict ((Ioc 0 δ) ×ˢ (Ioc 0 δ)) := by
        dsimp [μ, μ₀]; rw [Measure.prod_restrict]
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      dsimp [lam_fn]; linarith [hp.1.1, hp.2.1]
    rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, hμ_real] at hle
    dsimp [c_avg]
    calc (1 : ℝ) = (1 / δ ^ 2) * δ ^ 2 := by field_simp [hδpos.ne']
      _ ≤ (1 / δ ^ 2) * ∫ p, lam_fn p ∂μ := by gcongr
  let diff : ℝ × ℝ → ℝ := fun p => (∫ t, F (t, p) ∂ν) - lam_fn p * I
  have hdiff_int : Integrable diff μ := hF_int.integral_prod_right.sub (hlam_int.mul_const I)
  have hcI_eq : c_avg * I = (∫ t, H t ∂ν) - (1 / δ ^ 2) * ∫ p, diff p ∂μ := by
    have hsub := MeasureTheory.integral_sub hF_int.integral_prod_right (hlam_int.mul_const I)
    rw [MeasureTheory.integral_mul_const] at hsub
    dsimp [c_avg, diff] at hsub ⊢
    rw [hS_fubini, hsub]
    ring
  have hdiff_bound : |(1 / δ ^ 2) * ∫ p, diff p ∂μ| ≤ (3 / 100 : ℝ) / u ^ 3 := by
    have hpt : ∀ᵐ p ∂μ, ‖diff p‖ ≤ (3 / 100 : ℝ) / u ^ 3 := by
      have hμ_eq : μ = (volume.prod volume).restrict ((Ioc 0 δ) ×ˢ (Ioc 0 δ)) := by
        dsimp [μ, μ₀]; rw [Measure.prod_restrict]
      rw [hμ_eq]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
      rw [Real.norm_eq_abs]
      have hv0 : 0 < p.1 + p.2 := by linarith [hp.1.1, hp.2.1]
      have hv : p.1 + p.2 ≤ 2 / 100 := by dsimp [δ] at hp; linarith [hp.1.2, hp.2.2]
      have hsb := shift_diff_bound hx hv0 hv
      simpa only [diff, F, lam_fn, ν, I, u, add_assoc] using hsb
    have hint_diff : |∫ p, diff p ∂μ| ≤ δ ^ 2 * ((3 / 100 : ℝ) / u ^ 3) := by
      calc |∫ p, diff p ∂μ| = ‖∫ p, diff p ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ p, ‖diff p‖ ∂μ := MeasureTheory.norm_integral_le_integral_norm diff
        _ ≤ ∫ _, ((3 / 100 : ℝ) / u ^ 3) ∂μ :=
            MeasureTheory.integral_mono_ae hdiff_int.norm (integrable_const _) hpt
        _ = δ ^ 2 * ((3 / 100 : ℝ) / u ^ 3) := by
            rw [MeasureTheory.integral_const, smul_eq_mul, hμ_real]
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / δ ^ 2)]
    calc (1 / δ ^ 2) * |∫ p, diff p ∂μ|
        ≤ (1 / δ ^ 2) * (δ ^ 2 * ((3 / 100 : ℝ) / u ^ 3)) := by gcongr
      _ = (3 / 100 : ℝ) / u ^ 3 := by field_simp [hδpos.ne']
  have hcI_le : |c_avg * I| ≤ (277 / 100 : ℝ) / u ^ 3 := by
    rw [hcI_eq]
    calc |(∫ t, H t ∂ν) - (1 / δ ^ 2) * ∫ p, diff p ∂μ|
        ≤ |∫ t, H t ∂ν| + |(1 / δ ^ 2) * ∫ p, diff p ∂μ| := abs_sub _ _
      _ ≤ (274 / 100 : ℝ) / u ^ 3 + (3 / 100 : ℝ) / u ^ 3 := by linarith
      _ = (277 / 100 : ℝ) / u ^ 3 := by ring
  rw [abs_mul, abs_of_pos (by linarith : 0 < c_avg)] at hcI_le
  have h1I : |I| ≤ c_avg * |I| := le_mul_of_one_le_left (abs_nonneg I) hc_ge1
  exact h1I.trans hcI_le

/-! ### Step 9: ψ - θ tail integral and final assembly -/

private lemma psi_sub_theta_tail_bound {x : ℝ} (hx : (10 : ℝ) ^ 8 ≤ x) :
    IntegrableOn (fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * mertensK t) (Ioi x) ∧
      |∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t| ≤
        (11 / 100 : ℝ) / (Real.log x) ^ 3 := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 < x := by linarith
  let u : ℝ := Real.log x
  have hu18 : 18 < u := log_gt_18 hx
  have hupos : 0 < u := by linarith
  have hexpu : Real.exp u = x := Real.exp_log hxpos
  let C : ℝ := (12 / 10 : ℝ) * ((19 / 18 : ℝ) / u)
  have hIp := integrableOn_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := x) (by norm_num) hxpos
  have hdom_int : IntegrableOn (fun t : ℝ => C * t ^ (-3 / 2 : ℝ)) (Ioi x) := hIp.const_mul C
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * mertensK t)
      (volume.restrict (Ioi x)) :=
    ((Chebyshev.psi_mono.measurable.sub Chebyshev.theta_mono.measurable).mul
      measurable_mertensK).aestronglyMeasurable
  have hle : ∀ᵐ t ∂(volume.restrict (Ioi x)),
      ‖(Chebyshev.psi t - Chebyshev.theta t) * mertensK t‖ ≤ C * t ^ (-3 / 2 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htx : (10 : ℝ) ^ 8 ≤ t := hx.trans ht.le
    have ht1 : 1 < t := lt_trans hx1 ht
    have htpos : 0 < t := by linarith
    have hgap_nn : 0 ≤ Chebyshev.psi t - Chebyshev.theta t :=
      sub_nonneg.mpr (Chebyshev.theta_le_psi t)
    have hgap := psi_sub_theta_le_sqrt htx
    have hK := mertensK_le_inv_sq hx ht
    have hK_nn : 0 ≤ mertensK t := (mertensK_pos ht1).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hgap_nn, abs_of_pos (mertensK_pos ht1)]
    have hsq_pow : Real.sqrt t * t ^ (-2 : ℝ) = t ^ (-3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add htpos]; norm_num
    dsimp [C, u]
    calc (Chebyshev.psi t - Chebyshev.theta t) * mertensK t
        ≤ ((12 / 10 : ℝ) * Real.sqrt t) * (((19 / 18 : ℝ) / Real.log x) * t ^ (-2 : ℝ)) := by
          gcongr
      _ = ((12 / 10 : ℝ) * ((19 / 18 : ℝ) / Real.log x)) * (Real.sqrt t * t ^ (-2 : ℝ)) := by ring
      _ = ((12 / 10 : ℝ) * ((19 / 18 : ℝ) / Real.log x)) * t ^ (-3 / 2 : ℝ) := by rw [hsq_pow]
  have hint : IntegrableOn (fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * mertensK t) (Ioi x) :=
    Integrable.mono' hdom_int hmeas hle
  refine ⟨hint, ?_⟩
  have hdom_val : (∫ t in Ioi x, C * t ^ (-3 / 2 : ℝ)) ≤ (11 / 100 : ℝ) / u ^ 3 := by
    have hv : (∫ t in Ioi x, t ^ (-3 / 2 : ℝ)) = 2 * Real.exp (-u / 2) := by
      rw [integral_Ioi_rpow_of_lt (a := (-3 / 2 : ℝ)) (c := x) (by norm_num) hxpos,
        show (-3 / 2 : ℝ) + 1 = -1 / 2 by norm_num]
      have hxpow : x ^ (-1 / 2 : ℝ) = Real.exp (-u / 2) := by
        rw [← hexpu, ← Real.exp_mul]; congr 1; ring
      rw [hxpow]; ring
    rw [MeasureTheory.integral_const_mul, hv]
    have hdec := u_sq_mul_exp_neg_half_le_18 u hu18.le
    dsimp [C]
    rw [le_div_iff₀ (pow_pos hupos 3)]
    have hrearr : (12 / 10 : ℝ) * ((19 / 18 : ℝ) / u) * (2 * Real.exp (-u / 2)) * u ^ 3 =
        (12 / 10 : ℝ) * (19 / 18 : ℝ) * 2 * (u ^ 2 * Real.exp (-u / 2)) := by
      field_simp [hupos.ne']
    rw [hrearr]
    calc (12 / 10 : ℝ) * (19 / 18 : ℝ) * 2 * (u ^ 2 * Real.exp (-u / 2))
        ≤ (12 / 10 : ℝ) * (19 / 18 : ℝ) * 2 * (4 / 100 : ℝ) := by gcongr
      _ ≤ 11 / 100 := by norm_num
  calc |∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t|
      = ‖∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in Ioi x, ‖(Chebyshev.psi t - Chebyshev.theta t) * mertensK t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi x, C * t ^ (-3 / 2 : ℝ) :=
        MeasureTheory.integral_mono_ae hint.norm hdom_int hle
    _ ≤ (11 / 100 : ℝ) / u ^ 3 := hdom_val

theorem main_mawia_large (x : ℝ) (hlarge : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) -
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))| ≤
      4 / (Real.log x) ^ 3 := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog18 : (18 : ℝ) < Real.log x := log_gt_18 hlarge
  have hlogpos : 0 < Real.log x := by linarith
  have hid := TaoFivePrimes.reciprocal_primes_theta_tail_identity x hx2
  have htheta_x : (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) = Chebyshev.theta x :=
    (Chebyshev.theta_eq_sum_primesLE x).symm
  have htheta_fn : (fun t : ℝ =>
      ((∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ)) - t) *
        (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) =
      fun t : ℝ => (Chebyshev.theta t - t) * mertensK t := by
    funext t
    rw [← Chebyshev.theta_eq_sum_primesLE t]
    dsimp [mertensK]
    ring
  rw [htheta_x, htheta_fn] at hid
  -- Boundary term
  have hbd : |(Chebyshev.theta x - x) / (x * Real.log x)| ≤
      (71 / 100 : ℝ) / (Real.log x) ^ 3 := by
    have hbd_theta := abs_theta_sub_le_inv_log_sq hlarge
    rw [abs_div, abs_of_pos (mul_pos hxpos hlogpos)]
    calc |Chebyshev.theta x - x| / (x * Real.log x)
        ≤ ((71 / 100 : ℝ) * x / (Real.log x) ^ 2) / (x * Real.log x) := by gcongr
      _ = (71 / 100 : ℝ) / (Real.log x) ^ 3 := by field_simp [hxpos.ne', hlogpos.ne']
  -- Split theta tail integral into psi tail - (psi - theta) tail
  have hInt_psi := integrableOn_psiErr_mul_mertensK hlarge
  obtain ⟨hInt_gap, hgap_bd⟩ := psi_sub_theta_tail_bound hlarge
  have hpsi_bd := psi_tail_integral_bound hlarge
  have htheta_split : (∫ t in Ioi x, (Chebyshev.theta t - t) * mertensK t) =
      (∫ t in Ioi x, psiErr t * mertensK t) -
      (∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t) := by
    rw [← MeasureTheory.integral_sub hInt_psi hInt_gap]
    congr 1; funext t; dsimp [psiErr]; ring
  have htail_bd : |∫ t in Ioi x, (Chebyshev.theta t - t) * mertensK t| ≤
      (288 / 100 : ℝ) / (Real.log x) ^ 3 := by
    rw [htheta_split]
    calc |(∫ t in Ioi x, psiErr t * mertensK t) -
            (∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t)|
        ≤ |∫ t in Ioi x, psiErr t * mertensK t| +
            |∫ t in Ioi x, (Chebyshev.psi t - Chebyshev.theta t) * mertensK t| := abs_sub _ _
      _ ≤ (277 / 100 : ℝ) / (Real.log x) ^ 3 + (11 / 100 : ℝ) / (Real.log x) ^ 3 := by linarith
      _ = (288 / 100 : ℝ) / (Real.log x) ^ 3 := by ring
  -- Final triangle inequality
  have hdiff : (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) -
      (Real.eulerMascheroniConstant +
        ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) =
      (Chebyshev.theta x - x) / (x * Real.log x) -
        ∫ t in Ioi x, (Chebyshev.theta t - t) * mertensK t := by
    linarith
  rw [hdiff]
  calc |(Chebyshev.theta x - x) / (x * Real.log x) -
          ∫ t in Ioi x, (Chebyshev.theta t - t) * mertensK t|
      ≤ |(Chebyshev.theta x - x) / (x * Real.log x)| +
          |∫ t in Ioi x, (Chebyshev.theta t - t) * mertensK t| := abs_sub _ _
    _ ≤ (71 / 100 : ℝ) / (Real.log x) ^ 3 + (288 / 100 : ℝ) / (Real.log x) ^ 3 := by linarith
    _ = (359 / 100 : ℝ) / (Real.log x) ^ 3 := by ring
    _ ≤ 4 / (Real.log x) ^ 3 := by gcongr; norm_num

end MawiaReciprocalSumLargeProof

theorem solution (x : ℝ) (hlarge : 10 ^ 8 ≤ x) :
    |(∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) - Real.log (Real.log x) -
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ)))| ≤
      4 / (Real.log x) ^ 3 :=
  MawiaReciprocalSumLargeProof.main_mawia_large x hlarge

