-- Prove2me | solution 1 for LL_KLMidNum1127.endpoint_mid_numeric_S10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-28T18:23:27.910601+00:00
-- url     : https://prove2.me/submissions/da1049a4-ad45-44b6-8c5d-b9e6f02eedb2

import Definitions.hex_75.hex_44.Def_LL_KLMidNum1127_evenBase
import Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow
import Definitions.hex_ad.hex_66.Def_LL_KLMidNum1127_PrintedRow_threshold
import Definitions.hex_97.hex_1c.Def_LL_KLMidNum1127_PrintedRow_deltaQ
import Definitions.hex_81.hex_b1.Def_LL_KLMidNum1127_PrintedRow_uQ
import Definitions.hex_92.hex_32.Def_LL_KLMidNum1127_rowEndpointX
import Definitions.hex_1b.hex_d4.Def_LL_KLMidNum1127_tableTwo
import Definitions.hex_96.hex_c6.Def_LL_KLMidNum1127_weight
import Definitions.hex_72.hex_d3.Def_LL_KLMidNum1127_higherFactor

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

namespace KLMidNum1127_Sol

open LL_KLMidNum1127 Real Set MeasureTheory intervalIntegral

private lemma weight_eq_mul (m : ℕ) (t : ℝ) :
    weight m t = (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m) := by
  dsimp [weight]
  rw [mul_pow, mul_pow]
  ring

private lemma beta_integral (a b : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ b =
      (((a.factorial * b.factorial : ℕ) : ℝ)) / (((a + b + 1).factorial : ℕ) : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, add_zero]
    rw [integral_pow]
    simp only [one_pow]
    have h0 : (0 : ℝ) ^ (a + 1) = 0 := zero_pow (Nat.succ_ne_zero a)
    rw [h0, sub_zero, Nat.factorial_succ]
    push_cast
    have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    let u : ℝ → ℝ := fun t => (1 - t) ^ (b + 1)
    let u' : ℝ → ℝ := fun t => -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b)
    let v : ℝ → ℝ := fun t => t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ a
    have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa [Pi.sub_def] using (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
      refine (h1.pow (b + 1)).congr_deriv ?_
      dsimp [u']
      push_cast
      ring
    have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ => by
      refine ((hasDerivAt_pow (a + 1) t).div_const ((a + 1 : ℕ) : ℝ)).congr_deriv ?_
      dsimp [v']
      have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hu' : IntervalIntegrable u' volume 0 1 :=
      (Continuous.intervalIntegrable (by unfold u'; fun_prop) 0 1)
    have hv' : IntervalIntegrable v' volume 0 1 :=
      (Continuous.intervalIntegrable (by unfold v'; fun_prop) 0 1)
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hrew : (∫ t in (0 : ℝ)..1, t ^ a * (1 - t) ^ (b + 1)) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine integral_congr fun t _ => ?_
      change t ^ a * (1 - t) ^ (b + 1) = (1 - t) ^ (b + 1) * t ^ a
      ring
    rw [hrew, hibp]
    have hbd1 : u 1 = 0 := by simp [u]
    have hbd0 : v 0 = 0 := by
      change (0 : ℝ) ^ (a + 1) / ((a + 1 : ℕ) : ℝ) = 0
      rw [zero_pow (Nat.succ_ne_zero a), zero_div]
    rw [hbd1, hbd0, zero_mul, mul_zero, sub_zero, zero_sub]
    have hint2 : (-∫ t in (0 : ℝ)..1, u' t * v t) =
        (((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (a + 1) * (1 - t) ^ b := by
      have hcon : (∫ t in (0 : ℝ)..1, u' t * v t) =
          ∫ t in (0 : ℝ)..1, -(((b + 1 : ℕ) : ℝ) / ((a + 1 : ℕ) : ℝ)) *
            (t ^ (a + 1) * (1 - t) ^ b) := by
        refine integral_congr fun t _ => ?_
        change -(((b + 1 : ℕ) : ℝ) * (1 - t) ^ b) * (t ^ (a + 1) / ((a + 1 : ℕ) : ℝ)) = _
        ring
      rw [hcon, intervalIntegral.integral_const_mul]
      ring
    rw [hint2, ih (a + 1)]
    have hfac_a : (a + 1).factorial = (a + 1) * a.factorial := Nat.factorial_succ a
    have hfac_b : (b + 1).factorial = (b + 1) * b.factorial := Nat.factorial_succ b
    have hsum : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [hsum]
    have hden : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero _
    have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast [hfac_a, hfac_b]
    field_simp

private lemma integral_weight (m : ℕ) :
    ∫ t in (0 : ℝ)..1, weight m t =
      (4 : ℝ) ^ m * (((m.factorial : ℝ) ^ 2) / (((2 * m + 1).factorial : ℕ) : ℝ)) := by
  have hcon : (∫ t in (0 : ℝ)..1, weight m t) =
      ∫ t in (0 : ℝ)..1, (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m) := by
    refine integral_congr fun t _ => weight_eq_mul m t
  rw [hcon, intervalIntegral.integral_const_mul, beta_integral m m]
  have h2m : m + m + 1 = 2 * m + 1 := by omega
  rw [h2m]
  push_cast
  ring

private lemma integral_weight_pos (m : ℕ) : 0 < ∫ t in (0 : ℝ)..1, weight m t := by
  rw [integral_weight]
  have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2m : (0 : ℝ) < (2 * m + 1).factorial := by exact_mod_cast Nat.factorial_pos (2 * m + 1)
  positivity

private lemma contDiff_weight (m : ℕ) : ContDiff ℝ ⊤ (weight m) := by
  unfold weight
  fun_prop

private lemma iteratedDeriv_weight_zero {m k : ℕ} (hk : k < m) :
    iteratedDeriv k (weight m) 0 = 0 := by
  have heq : weight m = fun t : ℝ => (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m) :=
    funext (weight_eq_mul m)
  rw [heq, iteratedDeriv_const_mul_field]
  have hmul := iteratedDeriv_mul (f := fun t : ℝ => t ^ m) (g := fun t : ℝ => (1 - t) ^ m)
    (n := k) (x := (0 : ℝ)) (by fun_prop) (by fun_prop)
  change (4 : ℝ) ^ m * iteratedDeriv k ((fun t : ℝ => t ^ m) * (fun t : ℝ => (1 - t) ^ m)) 0 = 0
  rw [hmul]
  have hzero : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => t ^ m) 0 *
        iteratedDeriv (k - i) (fun t : ℝ => (1 - t) ^ m) 0 = 0 := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have him : i < m := lt_of_le_of_lt hik hk
    have hp : iteratedDeriv i (fun t : ℝ => t ^ m) (0 : ℝ) = 0 := by
      rw [iteratedDeriv_pow, zero_pow (by omega), mul_zero]
    rw [hp, mul_zero, zero_mul]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma iteratedDeriv_weight_one {m k : ℕ} (hk : k < m) :
    iteratedDeriv k (weight m) 1 = 0 := by
  have heq : weight m = fun t : ℝ => (4 : ℝ) ^ m * (t ^ m * (1 - t) ^ m) :=
    funext (weight_eq_mul m)
  rw [heq, iteratedDeriv_const_mul_field]
  have hmul := iteratedDeriv_mul (f := fun t : ℝ => t ^ m) (g := fun t : ℝ => (1 - t) ^ m)
    (n := k) (x := (1 : ℝ)) (by fun_prop) (by fun_prop)
  change (4 : ℝ) ^ m * iteratedDeriv k ((fun t : ℝ => t ^ m) * (fun t : ℝ => (1 - t) ^ m)) 1 = 0
  rw [hmul]
  have hzero : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * iteratedDeriv i (fun t : ℝ => t ^ m) 1 *
        iteratedDeriv (k - i) (fun t : ℝ => (1 - t) ^ m) 1 = 0 := by
    intro i _
    have hki : k - i < m := lt_of_le_of_lt (Nat.sub_le k i) hk
    have hcomp : iteratedDeriv (k - i) (fun t : ℝ => (1 - t) ^ m) (1 : ℝ) = 0 := by
      have hc := congrFun (iteratedDeriv_comp_const_sub (k - i) (fun t : ℝ => t ^ m) (1 : ℝ)) 1
      dsimp at hc
      rw [hc, iteratedDeriv_pow, sub_self, zero_pow (by omega), mul_zero]
      simp
    rw [hcomp, mul_zero]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma iteratedDeriv_two_mul_weight (m : ℕ) (t : ℝ) :
    iteratedDeriv (2 * m) (weight m) t =
      (-1 : ℝ) ^ m * (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) := by
  let F : ℕ → ℝ → ℝ := fun j x =>
    ((4 : ℝ) ^ m * (m.choose j : ℝ) * (-1 : ℝ) ^ (m - j)) * x ^ (m + (m - j))
  have hexp : weight m = ∑ j ∈ Finset.range (m + 1), F j := by
    ext x
    rw [Finset.sum_apply, weight_eq_mul m x]
    have h1x : (1 - x) ^ m =
        ∑ j ∈ Finset.range (m + 1), (1 : ℝ) ^ j * (-x) ^ (m - j) * (m.choose j : ℝ) := by
      rw [sub_eq_add_neg, add_pow (1 : ℝ) (-x) m]
    rw [h1x, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [F]
    rw [one_pow, one_mul, neg_pow x (m - j), pow_add]
    ring
  rw [hexp]
  have hsum := iteratedDeriv_sum (n := 2 * m) (x := t) (I := Finset.range (m + 1)) (f := F)
    fun j _ => by dsimp [F]; fun_prop
  rw [hsum]
  rw [Finset.sum_eq_single 0]
  · change iteratedDeriv (2 * m) (fun x : ℝ =>
        ((4 : ℝ) ^ m * (m.choose 0 : ℝ) * (-1 : ℝ) ^ (m - 0)) * x ^ (m + (m - 0))) t = _
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow]
    have heq2 : m + (m - 0) = 2 * m := by omega
    rw [heq2, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, Nat.choose_zero_right]
    simp only [Nat.sub_zero, Nat.cast_one, mul_one]
    ring
  · intro j hj hne
    have hjpos : 0 < j := Nat.pos_of_ne_zero hne
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjlt : m + (m - j) < 2 * m := by omega
    change iteratedDeriv (2 * m) (fun x : ℝ =>
        ((4 : ℝ) ^ m * (m.choose j : ℝ) * (-1 : ℝ) ^ (m - j)) * x ^ (m + (m - j))) t = 0
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
        Nat.descFactorial_eq_zero_iff_lt.mpr hjlt]
    simp
  · intro h0_not
    exfalso
    exact h0_not (Finset.mem_range.mpr (Nat.succ_pos m))

private lemma ibp_weight_step (m k : ℕ) (hk : k < m) :
    (∫ t in (0 : ℝ)..1, iteratedDeriv k (weight m) t * iteratedDeriv (2 * m - k) (weight m) t) =
      -(∫ t in (0 : ℝ)..1, iteratedDeriv (k + 1) (weight m) t *
          iteratedDeriv (2 * m - (k + 1)) (weight m) t) := by
  let u := iteratedDeriv k (weight m)
  let u' := iteratedDeriv (k + 1) (weight m)
  let v := iteratedDeriv (2 * m - (k + 1)) (weight m)
  let v' := iteratedDeriv (2 * m - k) (weight m)
  have hu : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := fun t _ => by
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k (weight m)) t :=
      ((contDiff_weight m).differentiable_iteratedDeriv k (by simp)) t
    have hsucc : u' = deriv u := iteratedDeriv_succ
    rw [hsucc]
    exact hdiff.hasDerivAt
  have hv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := fun t _ => by
    have hdiff : DifferentiableAt ℝ (iteratedDeriv (2 * m - (k + 1)) (weight m)) t :=
      ((contDiff_weight m).differentiable_iteratedDeriv (2 * m - (k + 1)) (by simp)) t
    have hidx : 2 * m - k = (2 * m - (k + 1)) + 1 := by omega
    have hsucc : v' = deriv v := by
      dsimp [v', v]
      rw [hidx]
      exact iteratedDeriv_succ
    rw [hsucc]
    exact hdiff.hasDerivAt
  have hu' : IntervalIntegrable u' volume 0 1 :=
    ((contDiff_weight m).continuous_iteratedDeriv (k + 1) le_top).intervalIntegrable 0 1
  have hv' : IntervalIntegrable v' volume 0 1 :=
    ((contDiff_weight m).continuous_iteratedDeriv (2 * m - k) le_top).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  dsimp [u, u', v, v'] at hibp
  rw [hibp, iteratedDeriv_weight_one hk, iteratedDeriv_weight_zero hk, zero_mul, zero_mul,
      sub_zero, zero_sub]

private lemma integral_iteratedDeriv_sq (m : ℕ) :
    ∫ t in (0 : ℝ)..1, (iteratedDeriv m (weight m) t) ^ 2 =
      (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t := by
  have hchain : ∀ k ≤ m,
      (∫ t in (0 : ℝ)..1, iteratedDeriv k (weight m) t * iteratedDeriv (2 * m - k) (weight m) t) =
        (-1 : ℝ) ^ k * ∫ t in (0 : ℝ)..1, weight m t * iteratedDeriv (2 * m) (weight m) t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk' : k < m := Nat.lt_of_succ_le hk
      have hstep := ibp_weight_step m k hk'
      have hih := ih hk'.le
      rw [pow_succ]
      linarith
  have hm := hchain m le_rfl
  have h2mm : 2 * m - m = m := by omega
  rw [h2mm] at hm
  have hsq : (∫ t in (0 : ℝ)..1, (iteratedDeriv m (weight m) t) ^ 2) =
      ∫ t in (0 : ℝ)..1, iteratedDeriv m (weight m) t * iteratedDeriv m (weight m) t := by
    refine integral_congr fun t _ => sq _
  rw [hsq, hm]
  have hrhs : (∫ t in (0 : ℝ)..1, weight m t * iteratedDeriv (2 * m) (weight m) t) =
      (-1 : ℝ) ^ m * (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t := by
    have hcon : (∫ t in (0 : ℝ)..1, weight m t * iteratedDeriv (2 * m) (weight m) t) =
        ∫ t in (0 : ℝ)..1,
          ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ)) * weight m t := by
      refine integral_congr fun t _ => ?_
      rw [iteratedDeriv_two_mul_weight m t]
      ring
    rw [hcon, intervalIntegral.integral_const_mul]
  rw [hrhs]
  have hm1 : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
    rw [← pow_add, ← two_mul]
    simp
  calc (-1 : ℝ) ^ m * ((-1 : ℝ) ^ m * (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, weight m t)
      = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) * ((4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) *
        ∫ t in (0 : ℝ)..1, weight m t) := by ring
    _ = (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t := by
        rw [hm1, one_mul]

private lemma intervalIntegral_abs_le_sqrt_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, |g t|) ≤ Real.sqrt (∫ t in (0 : ℝ)..1, g t ^ 2) := by
  let A : ℝ := ∫ t in (0 : ℝ)..1, |g t|
  have h1 : IntervalIntegrable (fun t => g t ^ 2) volume 0 1 := (hg.pow 2).intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => (2 * A) * |g t|) volume 0 1 :=
    (continuous_const.mul hg.abs).intervalIntegrable 0 1
  have h3 : IntervalIntegrable (fun _ : ℝ => A ^ 2) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (|g t| - A) ^ 2 := by
    refine integral_nonneg (by norm_num) fun t _ => sq_nonneg _
  have hexp : (∫ t in (0 : ℝ)..1, (|g t| - A) ^ 2) =
      (∫ t in (0 : ℝ)..1, g t ^ 2) - A ^ 2 := by
    have hrew : (∫ t in (0 : ℝ)..1, (|g t| - A) ^ 2) =
        ∫ t in (0 : ℝ)..1, (g t ^ 2 - (2 * A) * |g t| + A ^ 2) := by
      refine integral_congr fun t _ => ?_
      have hsq : |g t| ^ 2 = g t ^ 2 := sq_abs (g t)
      calc (|g t| - A) ^ 2 = |g t| ^ 2 - 2 * A * |g t| + A ^ 2 := by ring
        _ = g t ^ 2 - 2 * A * |g t| + A ^ 2 := by rw [hsq]
    rw [hrew, intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    change (∫ t in (0 : ℝ)..1, g t ^ 2) - 2 * A * A + (1 - 0) • A ^ 2 =
        (∫ t in (0 : ℝ)..1, g t ^ 2) - A ^ 2
    simp only [sub_zero, one_smul]
    ring
  have hAsq : A ^ 2 ≤ ∫ t in (0 : ℝ)..1, g t ^ 2 := by linarith
  exact Real.le_sqrt_of_sq_le hAsq

private lemma higherFactor_le_cs (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    higherFactor m δ ≤
      (1 + δ) ^ (m + 1) * ((((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ)) *
        Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
  dsimp [higherFactor]
  have hIpos : 0 < ∫ t in (0 : ℝ)..1, weight m t := integral_weight_pos m
  have hg : Continuous (iteratedDeriv m (weight m)) :=
    (contDiff_weight m).continuous_iteratedDeriv m le_top
  have hnum_le : (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) ≤
      (1 + δ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, |iteratedDeriv m (weight m) t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num) ?_ ?_ fun t ht => ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow (m + 1) |>.mul
        hg.abs).intervalIntegrable 0 1
    · exact (continuous_const.mul hg.abs).intervalIntegrable 0 1
    · refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      refine pow_le_pow_left₀ (by nlinarith [ht.1]) (by nlinarith [ht.2]) (m + 1)
  have hcs := intervalIntegral_abs_le_sqrt_sq hg
  rw [integral_iteratedDeriv_sq m] at hcs
  have hIeq := integral_weight m
  have hmfact_pos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h2m_pos : (0 : ℝ) < (2 * m).factorial := by exact_mod_cast Nat.factorial_pos (2 * m)
  have h2m1_pos : (0 : ℝ) < ((2 * m + 1).factorial : ℕ) := by
    exact_mod_cast Nat.factorial_pos (2 * m + 1)
  have hsqrt_eq :
      Real.sqrt ((4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t) /
        (∫ t in (0 : ℝ)..1, weight m t) =
      (((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
    rw [hIeq]
    set I : ℝ := (4 : ℝ) ^ m * ((m.factorial : ℝ) ^ 2 / (((2 * m + 1).factorial : ℕ) : ℝ))
    have hIpos' : 0 < I := by positivity
    have hsq_in : (4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * I =
        I ^ 2 * ((((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ)) ^ 2 *
          ((2 * m + 1 : ℕ) : ℝ) := by
      have h2m1_succ : (2 * m + 1).factorial = (2 * m + 1) * (2 * m).factorial :=
        Nat.factorial_succ (2 * m)
      dsimp [I]
      have hfac2 : (((2 * m + 1).factorial : ℕ) : ℝ) =
          ((2 * m + 1 : ℕ) : ℝ) * (((2 * m).factorial : ℕ) : ℝ) := by
        exact_mod_cast h2m1_succ
      rw [hfac2]
      field_simp
    rw [hsq_in, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hIpos'.le,
        Real.sqrt_sq (by positivity : 0 ≤ (((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ))]
    field_simp
  calc (∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t|) /
        (∫ t in (0 : ℝ)..1, weight m t)
      ≤ ((1 + δ) ^ (m + 1) * ∫ t in (0 : ℝ)..1, |iteratedDeriv m (weight m) t|) /
          (∫ t in (0 : ℝ)..1, weight m t) := by gcongr
    _ ≤ ((1 + δ) ^ (m + 1) *
          Real.sqrt ((4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t)) /
          (∫ t in (0 : ℝ)..1, weight m t) := by gcongr
    _ = (1 + δ) ^ (m + 1) *
          (Real.sqrt ((4 : ℝ) ^ m * (((2 * m).factorial : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, weight m t) /
            (∫ t in (0 : ℝ)..1, weight m t)) := by ring
    _ = (1 + δ) ^ (m + 1) * ((((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ)) *
          Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by rw [hsqrt_eq]; ring

private lemma factorial_add_le (a b : ℕ) :
    (a + b).factorial ≤ (a + b) ^ b * a.factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    rw [h1, Nat.factorial_succ]
    have hpow : (a + b) ^ b ≤ (a + b + 1) ^ b := Nat.pow_le_pow_left (by omega) b
    calc (a + b + 1) * (a + b).factorial
        ≤ (a + b + 1) * ((a + b) ^ b * a.factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ (a + b + 1) * ((a + b + 1) ^ b * a.factorial) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpow)
      _ = (a + b + 1) ^ (b + 1) * a.factorial := by rw [pow_succ']; ring

private lemma factorial_ratio_split_le (m j : ℕ) (hj : j ≤ m) :
    (((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ) ≤
      ((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j) := by
  have hm1 : (m + j).factorial ≤ (m + j) ^ j * m.factorial := factorial_add_le m j
  have hm2 : (2 * m).factorial ≤ (2 * m) ^ (m - j) * (m + j).factorial := by
    have h2 : 2 * m = (m + j) + (m - j) := by omega
    simpa [← h2] using factorial_add_le (m + j) (m - j)
  have hcomb : (2 * m).factorial ≤ (2 * m) ^ (m - j) * ((m + j) ^ j * m.factorial) :=
    hm2.trans (Nat.mul_le_mul_left _ hm1)
  have hreal : (((2 * m).factorial : ℕ) : ℝ) ≤
      ((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j) * (m.factorial : ℝ) := by
    exact_mod_cast (show (2 * m).factorial ≤ (m + j) ^ j * (2 * m) ^ (m - j) * m.factorial by
      linarith only [hcomb])
  have hmpos : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact (div_le_iff₀ hmpos).mpr hreal

private lemma row_numeric_bound (b k m j dUnits : ℕ) (p1 p2 : ℝ)
    (hbk : 2 * k ≤ b) (hm : 1 ≤ m) (hm64 : m ≤ 64) (hjm : j ≤ m)
    (hd : 4588 ≤ dUnits) (hd2 : dUnits ≤ 4685)
    (hp1 : ((m + j : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000) ≤ p1)
    (hp2 : ((2 * m : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000) ≤ p2)
    (hmain :
      (3 * 12) * (3 * (((m : ℝ) * 10 ^ 12) / (dUnits : ℝ) + 1)) *
        (p1 ^ j * p2 ^ (m - j)) * ((2 / 5 : ℝ) ^ k * 2) ≤ (1 / 100000 : ℝ)) :
    higherFactor m ((dUnits : ℝ) / 10 ^ 12) *
        (Real.exp (((dUnits : ℝ) / 10 ^ 12) / m) + 1) /
      ((Real.exp (((dUnits : ℝ) / 10 ^ 12) / m) - 1) * ((dUnits : ℝ) / 10 ^ 12) ^ m) *
      (1 / (30610000000 : ℝ) ^ m) *
      (Real.exp b / (Real.exp (((dUnits : ℝ) / 10 ^ 12) / m) * (1 + (dUnits : ℝ) / 10 ^ 12))) ^
        ((1 : ℝ) / 2 - 1) ≤ (1 / 100000 : ℝ) := by
  set δ : ℝ := (dUnits : ℝ) / 10 ^ 12
  set u : ℝ := δ / (m : ℝ)
  have hδpos : 0 < δ := by positivity
  have hδlt : δ ≤ 1 / 10 ^ 6 := by
    dsimp [δ]
    have : (dUnits : ℝ) ≤ 4685 := by exact_mod_cast hd2
    linarith
  have hupos : 0 < u := by positivity
  have hult : u ≤ 1 / 2 := by
    dsimp [u, δ]
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (dUnits : ℝ) ≤ 4685 := by exact_mod_cast hd2
    calc (dUnits : ℝ) / 10 ^ 12 / (m : ℝ) ≤ 4685 / 10 ^ 12 / 1 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have h1pδ_pow : (1 + δ) ^ (m + 1) ≤ 3 := by
    have h1e : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hpow : (1 + δ) ^ (m + 1) ≤ (Real.exp δ) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) h1e (m + 1)
    have hexp_mul : (Real.exp δ) ^ (m + 1) = Real.exp (((m + 1 : ℕ) : ℝ) * δ) := by
      rw [← Real.exp_nat_mul]
    have hmδ : ((m + 1 : ℕ) : ℝ) * δ ≤ 1 := by
      have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 65 := by
        have : (m : ℝ) ≤ 64 := by exact_mod_cast hm64
        push_cast; linarith
      nlinarith [hm_le, hδlt]
    have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact hpow.trans (hexp_mul ▸ (Real.exp_le_exp.mpr hmδ).trans he1)
  have hhf : higherFactor m δ ≤
      (3 * 12) * (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) := by
    have h1 := higherFactor_le_cs m hδpos.le
    have hfac := factorial_ratio_split_le m j hjm
    have hsqrt : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) ≤ 12 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
      have : (m : ℝ) ≤ 64 := by exact_mod_cast hm64
      push_cast
      linarith
    calc higherFactor m δ
        ≤ (1 + δ) ^ (m + 1) * ((((2 * m).factorial : ℕ) : ℝ) / (m.factorial : ℝ)) *
            Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := h1
      _ ≤ 3 * (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) * 12 := by gcongr
      _ = (3 * 12) * (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) := by ring
  have heu_lb : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
  have heu_ub : Real.exp u ≤ 2 := by
    have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h2 : (1 / 2 : ℝ) ≤ Real.exp (-u) := by linarith
    rw [Real.exp_neg, inv_eq_one_div, le_div_iff₀ (Real.exp_pos u)] at h2
    linarith
  have hexp_sub : u ≤ Real.exp u - 1 := by linarith
  have hfac_u : (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 * ((m : ℝ) * 10 ^ 12 / (dUnits : ℝ) + 1) := by
    have hden_pos : 0 < Real.exp u - 1 := lt_of_lt_of_le hupos hexp_sub
    have hnum_le : Real.exp u + 1 ≤ 3 := by linarith
    have hdiv : (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 / u := by
      calc (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 / (Real.exp u - 1) := by gcongr
        _ ≤ 3 / u := by gcongr
    have hu_inv : 1 / u = (m : ℝ) * 10 ^ 12 / (dUnits : ℝ) := by
      dsimp [u, δ]
      field_simp
    calc (Real.exp u + 1) / (Real.exp u - 1) ≤ 3 / u := hdiv
      _ = 3 * (1 / u) := by ring
      _ ≤ 3 * ((m : ℝ) * 10 ^ 12 / (dUnits : ℝ) + 1) := by
          rw [hu_inv]; linarith
  have he1 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    norm_num at h ⊢
    linarith
  have heb_lb : (27 / 10 : ℝ) ^ (b : ℝ) ≤ Real.exp b := by
    have hr : (27 / 10 : ℝ) ^ (b : ℝ) = ((27 / 10 : ℝ) ^ b) := by norm_cast
    have hex : Real.exp b = (Real.exp 1) ^ b := by rw [← Real.exp_nat_mul, mul_one]
    rw [hr, hex]
    exact pow_le_pow_left₀ (by norm_num) he1 b
  have hXpos : 0 < Real.exp b / (Real.exp u * (1 + δ)) := by positivity
  have hpow_neg :
      (Real.exp b / (Real.exp u * (1 + δ))) ^ ((1 : ℝ) / 2 - 1) ≤
        ((2 / 5 : ℝ) ^ k) * 2 := by
    have hexp_eq : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by ring
    rw [hexp_eq, Real.rpow_neg hXpos.le, Real.div_rpow (Real.exp_pos b).le (by positivity),
        inv_div]
    have hnum_ub : (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) ≤ 2 := by
      have hprod : Real.exp u * (1 + δ) ≤ 4 := by nlinarith [heu_ub, hδlt]
      calc (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hprod (by norm_num)
        _ = 2 := by
            rw [← Real.sqrt_eq_rpow]
            norm_num
    have hden_lb : (27 / 10 : ℝ) ^ k ≤ (Real.exp b) ^ (1 / 2 : ℝ) := by
      have he2k : ((27 / 10 : ℝ) ^ k) ^ 2 ≤ Real.exp b := by
        rw [← pow_mul, mul_comm k 2]
        have hr : (27 / 10 : ℝ) ^ (2 * k) ≤ (27 / 10 : ℝ) ^ b :=
          pow_le_pow_right₀ (by norm_num) hbk
        have hr' : (27 / 10 : ℝ) ^ b = (27 / 10 : ℝ) ^ (b : ℝ) := by norm_cast
        exact hr.trans (hr' ▸ heb_lb)
      have hsq : (Real.exp b) ^ (1 / 2 : ℝ) = Real.sqrt (Real.exp b) := by
        rw [Real.sqrt_eq_rpow]
      rw [hsq]
      exact Real.le_sqrt_of_sq_le he2k
    have hinv : ((27 / 10 : ℝ) ^ k)⁻¹ ≤ (2 / 5 : ℝ) ^ k := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
    calc (Real.exp u * (1 + δ)) ^ (1 / 2 : ℝ) / (Real.exp b) ^ (1 / 2 : ℝ)
        ≤ 2 / (27 / 10 : ℝ) ^ k := by gcongr
      _ = ((27 / 10 : ℝ) ^ k)⁻¹ * 2 := by rw [div_eq_mul_inv, mul_comm]
      _ ≤ (2 / 5 : ℝ) ^ k * 2 := by gcongr
  have hm_split :
      (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) * (δ ^ m)⁻¹ *
          (1 / (30610000000 : ℝ) ^ m) ≤
        p1 ^ j * p2 ^ (m - j) := by
    have hsplit : (δ * 30610000000) ^ m =
        (δ * 30610000000) ^ j * (δ * 30610000000) ^ (m - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjm]
    have hcomb_eq :
        (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) * (δ ^ m)⁻¹ *
            (1 / (30610000000 : ℝ) ^ m) =
          (((m + j : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000)) ^ j *
            (((2 * m : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000)) ^ (m - j) := by
      have hδ_mul : δ * 30610000000 = (dUnits : ℝ) * 30610000000 / 10 ^ 12 := by
        dsimp [δ]; ring
      have h1 : (((m + j : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000)) =
          ((m + j : ℕ) : ℝ) / (δ * 30610000000) := by
        rw [hδ_mul]; field_simp
      have h2 : (((2 * m : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000)) =
          ((2 * m : ℕ) : ℝ) / (δ * 30610000000) := by
        rw [hδ_mul]; field_simp
      have hδm_ne : δ ^ m ≠ 0 := pow_ne_zero m hδpos.ne'
      have hd_ne : (dUnits : ℝ) ≠ 0 := by positivity
      rw [h1, h2]
      conv_rhs => rw [div_pow, div_pow, div_mul_div_comm, ← hsplit, mul_pow]
      field_simp
    rw [hcomb_eq]
    have hnn1 : 0 ≤ ((m + j : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000) := by positivity
    have hnn2 : 0 ≤ ((2 * m : ℕ) : ℝ) * 10 ^ 12 / ((dUnits : ℝ) * 30610000000) := by positivity
    have hp1_nn : 0 ≤ p1 := hnn1.trans hp1
    exact mul_le_mul (pow_le_pow_left₀ hnn1 hp1 j) (pow_le_pow_left₀ hnn2 hp2 (m - j))
      (pow_nonneg hnn2 (m - j)) (pow_nonneg hp1_nn j)
  have h1 : 0 ≤ higherFactor m δ := by
    dsimp [higherFactor]
    have hnum_nn : 0 ≤ ∫ t in (0 : ℝ)..1, (1 + δ * t) ^ (m + 1) * |iteratedDeriv m (weight m) t| :=
      integral_nonneg (by norm_num) fun t ht =>
        mul_nonneg (pow_nonneg (by nlinarith [ht.1]) _) (abs_nonneg _)
    exact div_nonneg hnum_nn (integral_weight_pos m).le
  have h2 : 0 ≤ (Real.exp u + 1) / (Real.exp u - 1) :=
    div_nonneg (by positivity) (lt_of_lt_of_le hupos hexp_sub).le
  have hrew_lhs :
      higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
          (1 / (30610000000 : ℝ) ^ m) *
          (Real.exp b / (Real.exp u * (1 + δ))) ^ ((1 : ℝ) / 2 - 1) =
        (higherFactor m δ * (δ ^ m)⁻¹ * (1 / (30610000000 : ℝ) ^ m)) *
          ((Real.exp u + 1) / (Real.exp u - 1)) *
          (Real.exp b / (Real.exp u * (1 + δ))) ^ ((1 : ℝ) / 2 - 1) := by
    have hdne : (δ : ℝ) ^ m ≠ 0 := pow_ne_zero m hδpos.ne'
    have hene : Real.exp u - 1 ≠ 0 := (lt_of_lt_of_le hupos hexp_sub).ne'
    field_simp
  change higherFactor m δ * (Real.exp u + 1) / ((Real.exp u - 1) * δ ^ m) *
      (1 / (30610000000 : ℝ) ^ m) *
      (Real.exp b / (Real.exp u * (1 + δ))) ^ ((1 : ℝ) / 2 - 1) ≤ (1 / 100000 : ℝ)
  rw [hrew_lhs]
  calc (higherFactor m δ * (δ ^ m)⁻¹ * (1 / (30610000000 : ℝ) ^ m)) *
        ((Real.exp u + 1) / (Real.exp u - 1)) *
        (Real.exp b / (Real.exp u * (1 + δ))) ^ ((1 : ℝ) / 2 - 1)
      ≤ (((3 * 12) * (((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j))) *
          (δ ^ m)⁻¹ * (1 / (30610000000 : ℝ) ^ m)) *
          (3 * ((m : ℝ) * 10 ^ 12 / (dUnits : ℝ) + 1)) *
          (((2 / 5 : ℝ) ^ k) * 2) := by
        gcongr
    _ = (3 * 12) * (3 * ((m : ℝ) * 10 ^ 12 / (dUnits : ℝ) + 1)) *
          ((((m + j : ℕ) : ℝ) ^ j * ((2 * m : ℕ) : ℝ) ^ (m - j)) *
            (δ ^ m)⁻¹ * (1 / (30610000000 : ℝ) ^ m)) *
          (((2 / 5 : ℝ) ^ k) * 2) := by ring
    _ ≤ (3 * 12) * (3 * ((m : ℝ) * 10 ^ 12 / (dUnits : ℝ) + 1)) *
          (p1 ^ j * p2 ^ (m - j)) * (((2 / 5 : ℝ) ^ k) * 2) := by gcongr
    _ ≤ 1 / 100000 := hmain

private lemma row_goal_eq (r : PrintedRow) (hb : r.logIndex ≠ 0) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) =
      higherFactor r.m ((r.deltaUnits : ℝ) / 10 ^ 12) *
        (Real.exp (((r.deltaUnits : ℝ) / 10 ^ 12) / r.m) + 1) /
      ((Real.exp (((r.deltaUnits : ℝ) / 10 ^ 12) / r.m) - 1) * ((r.deltaUnits : ℝ) / 10 ^ 12) ^ r.m) *
      (1 / (30610000000 : ℝ) ^ r.m) *
      (Real.exp r.logIndex / (Real.exp (((r.deltaUnits : ℝ) / 10 ^ 12) / r.m) * (1 + (r.deltaUnits : ℝ) / 10 ^ 12))) ^
        ((1 : ℝ) / 2 - 1) := by
  have hd : (r.deltaQ : ℝ) = (r.deltaUnits : ℝ) / 10 ^ 12 := by
    dsimp [PrintedRow.deltaQ]
    push_cast
    rfl
  have hu : (r.uQ : ℝ) = ((r.deltaUnits : ℝ) / 10 ^ 12) / (r.m : ℝ) := by
    dsimp [PrintedRow.uQ]
    rw [Rat.cast_div, hd, Rat.cast_natCast]
  have ht : r.threshold = Real.exp r.logIndex := by
    dsimp [PrintedRow.threshold]
    exact if_neg hb
  dsimp [rowEndpointX]
  rw [ht, hd, hu]

end KLMidNum1127_Sol

open LL_KLMidNum1127 Real Set MeasureTheory

theorem solution {r : PrintedRow} (hr : r ∈ tableTwo)
    (hhigh : 58 ≤ r.logIndex) :
    higherFactor r.m r.deltaQ * (Real.exp r.uQ + 1) / ((Real.exp r.uQ - 1) * (r.deltaQ : ℝ) ^ r.m) *
        (1 / (30610000000 : ℝ) ^ r.m) * rowEndpointX r ^ ((1 : ℝ) / 2 - 1) ≤ 1 / 100000 := by
  rw [KLMidNum1127_Sol.row_goal_eq r (by omega)]
  simp only [tableTwo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact absurd hhigh (by decide)
  · dsimp only
    exact KLMidNum1127_Sol.row_numeric_bound 58 29 61 31 4590 (2 / 3) (9 / 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    exact KLMidNum1127_Sol.row_numeric_bound 59 29 61 31 4589 (2 / 3) (9 / 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    exact KLMidNum1127_Sol.row_numeric_bound 60 29 61 31 4588 (2 / 3) (9 / 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
  · dsimp only
    exact KLMidNum1127_Sol.row_numeric_bound 150 75 64 32 4685 (7 / 10) (9 / 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by norm_num) (by norm_num) (by norm_num)
