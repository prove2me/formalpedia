-- Prove2me | solution 2 for TaoFivePrimes.reciprocal_prime_sum_upper_bound_strict
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T06:52:45.696625+00:00
-- url     : https://prove2.me/submissions/dc03910c-bd22-46c6-b7c4-d5590b45f1aa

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

namespace ReciprocalPrimeSumProof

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

/-! ### Step 4: Exponential decay helpers and |ψ(x) - x| ≤ 0.69 * x / (log x)^2 for x ≥ exp 23 -/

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
  -- Bound each of the 5 terms of (E + h) / x * u^2:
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
  -- Term A: h ≤ (11 / 10000) * exp(-u/24) * x
  -- Term B: 4 * (164 / 10^12) * z^(23/8) / h^2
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
  -- Term C: 32 * z^(1/2)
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
  -- Term D: 2 ≤ 2 * exp(-u) * x ≤ (2 / 98700) * exp(-u/2) * x
  have htermD : (2 : ℝ) ≤ (1 / 10000 : ℝ) * Real.exp (-u / 2) * x := by
    rw [← hexpu]
    have h1 : Real.exp (-u / 2) * Real.exp u = Real.exp (u / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, h1]
    have h2 : (98700 : ℝ) ≤ Real.exp (u / 2) :=
      exp_half_23_ge.trans (Real.exp_le_exp.mpr (by linarith))
    linarith
  -- Term E: 512 * z^(3/2) / h^2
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
  -- Combine all 5 terms and multiply by u^2:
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

/-! ### Step 5: ψ(x) - θ(x) ≤ 1.2 * √x and unified |θ(x) - x| ≤ 0.71 * x / (log x)^2 for x ≥ 10^8 -/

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

/-! ### Step 6: Tail integral evaluation and strict Mertens upper bound -/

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

theorem main_strict (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) <
      Real.log (Real.log x) + Real.eulerMascheroniConstant +
        (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) := by
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) < x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog18 : (18 : ℝ) < Real.log x := log_gt_18 hx
  have hlogpos : 0 < Real.log x := by linarith
  have hid := TaoFivePrimes.reciprocal_primes_theta_tail_identity x hx2
  -- Rewrite sums of log p as Chebyshev.theta
  have htheta_x : (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ)) = Chebyshev.theta x :=
    (Chebyshev.theta_eq_sum_primesLE x).symm
  have htheta_fn : (fun t : ℝ =>
      ((∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log (p : ℝ)) - t) *
        (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)) =
      fun t : ℝ => (Chebyshev.theta t - t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2) := by
    funext t
    rw [← Chebyshev.theta_eq_sum_primesLE t]
  rw [htheta_x, htheta_fn] at hid
  -- Boundary term bound
  have hbd_theta := abs_theta_sub_le_inv_log_sq hx
  have hbd : |(Chebyshev.theta x - x) / (x * Real.log x)| ≤
      (71 / 100 : ℝ) / (Real.log x) ^ 3 := by
    rw [abs_div, abs_of_pos (mul_pos hxpos hlogpos)]
    calc |Chebyshev.theta x - x| / (x * Real.log x)
        ≤ ((71 / 100 : ℝ) * x / (Real.log x) ^ 2) / (x * Real.log x) := by gcongr
      _ = (71 / 100 : ℝ) / (Real.log x) ^ 3 := by field_simp [hxpos.ne', hlogpos.ne']
  -- Tail integral bound
  have hI3 := integral_Ioi_inv_mul_log_pow x hx1 3 (by norm_num)
  have hI4 := integral_Ioi_inv_mul_log_pow x hx1 4 (by norm_num)
  let dom : ℝ → ℝ := fun t =>
    (71 / 100 : ℝ) * (1 / (t * (Real.log t) ^ 3) + 1 / (t * (Real.log t) ^ 4))
  have hdom_int : IntegrableOn dom (Ioi x) :=
    (hI3.1.add hI4.1).const_mul (71 / 100 : ℝ)
  have hdom_val : (∫ t in Ioi x, dom t) =
      (71 / 100 : ℝ) * (1 / (2 * (Real.log x) ^ 2) + 1 / (3 * (Real.log x) ^ 3)) := by
    dsimp [dom]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add hI3.1 hI4.1, hI3.2, hI4.2]
    norm_num
  let f : ℝ → ℝ := fun t =>
    (Chebyshev.theta t - t) * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi x)) := by
    have hm1 : Measurable Chebyshev.theta := Chebyshev.theta_mono.measurable
    have hm : Measurable f := by
      dsimp [f]
      exact (((hm1.sub measurable_id).mul (Real.measurable_log.add measurable_const)).div
        ((measurable_id.pow_const 2).mul (Real.measurable_log.pow_const 2)))
    exact hm.aestronglyMeasurable
  have hf_le_dom : ∀ᵐ t ∂(volume.restrict (Ioi x)), ‖f t‖ ≤ dom t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htx : (10 : ℝ) ^ 8 ≤ t := hx.trans (le_of_lt ht)
    have ht1 : 1 < t := lt_trans hx1 ht
    have htpos : 0 < t := by linarith
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hth := abs_theta_sub_le_inv_log_sq htx
    rw [Real.norm_eq_abs]
    dsimp [f, dom]
    rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < Real.log t + 1),
      abs_of_pos (by positivity : 0 < t ^ 2 * (Real.log t) ^ 2)]
    calc |Chebyshev.theta t - t| * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
        ≤ ((71 / 100 : ℝ) * t / (Real.log t) ^ 2) * (Real.log t + 1) /
            (t ^ 2 * (Real.log t) ^ 2) := by gcongr
      _ = (71 / 100 : ℝ) * (1 / (t * (Real.log t) ^ 3) + 1 / (t * (Real.log t) ^ 4)) := by
        field_simp [htpos.ne', hlogt.ne']
  have hf_int : IntegrableOn f (Ioi x) :=
    Integrable.mono' hdom_int hf_meas hf_le_dom
  have hint_abs : |∫ t in Ioi x, f t| ≤
      (71 / 100 : ℝ) * (1 / (2 * (Real.log x) ^ 2) + 1 / (3 * (Real.log x) ^ 3)) := by
    calc |∫ t in Ioi x, f t|
        = ‖∫ t in Ioi x, f t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ t in Ioi x, ‖f t‖ := MeasureTheory.norm_integral_le_integral_norm f
      _ ≤ ∫ t in Ioi x, dom t :=
        MeasureTheory.integral_mono_ae hf_int.norm hdom_int hf_le_dom
      _ = (71 / 100 : ℝ) * (1 / (2 * (Real.log x) ^ 2) + 1 / (3 * (Real.log x) ^ 3)) := hdom_val
  -- Combine boundary + integral and compare strictly with log(1 + 1 / (2 (log x)^2))
  have hlog_lower : (324 / 649 : ℝ) / (Real.log x) ^ 2 <
      Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) := by
    let u : ℝ := 1 / (2 * (Real.log x) ^ 2)
    have hupos : 0 < u := by dsimp [u]; positivity
    have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + u)
    have hsimp : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [(by linarith : (1 + u) ≠ 0)]
      ring
    rw [hsimp] at h1
    have hu_lt : u < 1 / 648 := by
      dsimp [u]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hstrict : (324 / 649 : ℝ) / (Real.log x) ^ 2 < u / (1 + u) := by
      dsimp [u] at hu_lt ⊢
      rw [div_lt_div_iff₀ (sq_pos_of_pos hlogpos) (by positivity)]
      have hden : 1 + 1 / (2 * (Real.log x) ^ 2) < 649 / 648 := by linarith
      have hmul : (324 / 649 : ℝ) * (1 + 1 / (2 * (Real.log x) ^ 2)) < 1 / 2 := by linarith
      have hne : (Real.log x) ^ 2 ≠ 0 := (sq_pos_of_pos hlogpos).ne'
      have : 1 / (2 * (Real.log x) ^ 2) * (Real.log x) ^ 2 = 1 / 2 := by
        field_simp [hne]
      linarith
    exact lt_of_lt_of_le hstrict h1
  have herr_le : (Chebyshev.theta x - x) / (x * Real.log x) - ∫ t in Ioi x, f t ≤
      (2201 / 5400 : ℝ) / (Real.log x) ^ 2 := by
    have h1 : (Chebyshev.theta x - x) / (x * Real.log x) ≤ (71 / 100 : ℝ) / (Real.log x) ^ 3 :=
      (le_abs_self _).trans hbd
    have h2 : -(∫ t in Ioi x, f t) ≤
        (71 / 100 : ℝ) * (1 / (2 * (Real.log x) ^ 2) + 1 / (3 * (Real.log x) ^ 3)) :=
      (neg_le_abs _).trans hint_abs
    have h3 : (1 : ℝ) / (Real.log x) ^ 3 ≤ (1 / 18 : ℝ) / (Real.log x) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hlogpos 3) (sq_pos_of_pos hlogpos)]
      nlinarith [sq_pos_of_pos hlogpos]
    have hcomb : (71 / 100 : ℝ) / (Real.log x) ^ 3 +
        (71 / 100 : ℝ) * (1 / (2 * (Real.log x) ^ 2) + 1 / (3 * (Real.log x) ^ 3)) =
        (71 / 200 : ℝ) / (Real.log x) ^ 2 + (284 / 300 : ℝ) * (1 / (Real.log x) ^ 3) := by ring
    have hcomb2 : (71 / 200 : ℝ) / (Real.log x) ^ 2 + (284 / 300 : ℝ) * ((1 / 18 : ℝ) / (Real.log x) ^ 2) =
        (2201 / 5400 : ℝ) / (Real.log x) ^ 2 := by ring
    have hstep : (284 / 300 : ℝ) * (1 / (Real.log x) ^ 3) ≤
        (284 / 300 : ℝ) * ((1 / 18 : ℝ) / (Real.log x) ^ 2) := by gcongr
    linarith
  have hcomp : (2201 / 5400 : ℝ) / (Real.log x) ^ 2 < (324 / 649 : ℝ) / (Real.log x) ^ 2 := by
    apply div_lt_div_of_pos_right _ (sq_pos_of_pos hlogpos)
    norm_num
  have hstrict_err : (Chebyshev.theta x - x) / (x * Real.log x) - ∫ t in Ioi x, f t <
      Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) :=
    lt_trans (lt_of_le_of_lt herr_le hcomp) hlog_lower
  change (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) =
      Real.log (Real.log x) +
        (Real.eulerMascheroniConstant +
          ∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
      (Chebyshev.theta x - x) / (x * Real.log x) - ∫ t in Ioi x, f t at hid
  linarith

end ReciprocalPrimeSumProof

theorem solution (x : ℝ) (hx : 10 ^ 8 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, 1 / (p : ℝ)) <
      Real.log (Real.log x) + Real.eulerMascheroniConstant +
        (∑' p : Nat.Primes, (Real.log (1 - 1 / (p : ℝ)) + 1 / (p : ℝ))) +
        Real.log (1 + 1 / (2 * (Real.log x) ^ 2)) :=
  ReciprocalPrimeSumProof.main_strict x hx
