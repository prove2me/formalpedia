-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_lowR
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:56:37.362308+00:00
-- url     : https://prove2.me/submissions/2a63273d-0f0a-4eb2-a299-cfe75af63448
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_fc.hex_7d.Thm_OfflineStochMatch_Attenuation_side_lc_two_core

namespace OfflineStochMatch.Attenuation.MidProof

open intervalIntegral

/-- `J k c = ∫₀¹ vᵏ e^{-vc} dv`. -/
noncomputable def J (k : ℕ) (c : ℝ) : ℝ := ∫ v in (0 : ℝ)..1, v ^ k * Real.exp (-(v * c))

lemma J_zero (c : ℝ) : c * J 0 c = 1 - Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => -Real.exp (-(v * c))) (c * (x ^ 0 * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    exact (h1.exp).fun_neg.congr_deriv (by ring)
  have hi : IntervalIntegrable (fun x : ℝ => c * (x ^ 0 * Real.exp (-(x * c)))) MeasureTheory.volume 0 1 := by
    apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at this
  rw [this]; simp; ring

lemma J_succ (c : ℝ) (k : ℕ) : ((k : ℝ) + 1) * J k c - c * J (k + 1) c = Real.exp (-c) := by
  unfold J
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun v : ℝ => v ^ (k + 1) * Real.exp (-(v * c)))
        (((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))) - c * (x ^ (k + 1) * Real.exp (-(x * c)))) x := by
    intro x _
    have h1 : HasDerivAt (fun v : ℝ => -(v * c)) (-c) x := by
      simpa using ((hasDerivAt_id' x).mul_const c).fun_neg
    have h2 := hasDerivAt_pow (k + 1) x
    exact (h2.fun_mul h1.exp).congr_deriv (by push_cast; ring)
  have hi1 : IntervalIntegrable (fun x : ℝ => ((k : ℝ) + 1) * (x ^ k * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have hi2 : IntervalIntegrable (fun x : ℝ => c * (x ^ (k + 1) * Real.exp (-(x * c))))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd (hi1.sub hi2)
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at this
  rw [this]; simp

lemma J_nonneg (k : ℕ) (c : ℝ) : 0 ≤ J k c := by
  unfold J
  apply intervalIntegral.integral_nonneg zero_le_one
  intro v hv; have := hv.1; positivity

lemma J_anti (k : ℕ) {c1 c2 : ℝ} (h : c1 ≤ c2) : J k c2 ≤ J k c1 := by
  unfold J
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hv.1 k)
  apply Real.exp_le_exp.2; nlinarith [hv.1]

lemma int_Ps (K Θ : ℝ) :
    (∫ v in (0:ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ)) = J 0 K + Θ * J 1 K := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr; intro v _; simp only [pow_zero, pow_one]; ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

lemma int_Ps1 (K Θ : ℝ) :
    (∫ v in (0:ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ)) = J 1 K + Θ * J 2 K := by
  unfold J
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add]
  · apply intervalIntegral.integral_congr; intro v _; simp only [pow_one]; ring
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop

lemma int_Ph1 (K : ℝ) : (∫ v in (0:ℝ)..1, v * Real.exp (-(v * K))) = J 1 K := by
  unfold J; simp only [pow_one]

lemma int_psi (K : ℝ) : (∫ v in (0:ℝ)..1, Real.exp (-(v * K))) = J 0 K := by
  unfold J; simp only [pow_zero, one_mul]

/-- `1 - ∏ (1 - a_g) = Σ_f a_f ∫₀¹ ∏_{g ≠ f} (1 - v a_g) dv`. -/
lemma prod_ftc {ι : Type} [DecidableEq ι] (D : Finset ι) (a : ι → ℝ) :
    1 - ∏ g ∈ D, (1 - a g) = ∑ f ∈ D, a f * ∫ v in (0:ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => -∏ g ∈ D, (1 - v * a g))
      (∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g)) x := by
    intro x _
    have h := HasDerivAt.fun_finsetProd (u := D) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
    refine h.neg.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro f _; simp only [smul_eq_mul]; ring
  have hi : IntervalIntegrable (fun x : ℝ => ∑ f ∈ D, a f * ∏ g ∈ D.erase f, (1 - x * a g))
      MeasureTheory.volume 0 1 := by apply Continuous.intervalIntegrable; fun_prop
  have := integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_finsetSum] at this
  · simp only [intervalIntegral.integral_const_mul] at this
    rw [this]; simp; ring
  · intro f _; apply Continuous.intervalIntegrable; fun_prop

lemma m_step (v s y : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hs0 : 0 ≤ s) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hsy : s + y ≤ 2) :
    1 - v * (s + y) + v ^ 2 * max (s + y - 1) 0 ≤
      (1 - v * y) * (1 - v * s + v ^ 2 * max (s - 1) 0) := by
  rcases le_total s 1 with hs1 | hs1
  · rw [max_eq_right (by linarith : s - 1 ≤ 0)]
    rcases le_total (s + y) 1 with h | h
    · rw [max_eq_right (by linarith : s + y - 1 ≤ 0)]; nlinarith [mul_nonneg hs0 hy0, sq_nonneg v]
    · rw [max_eq_left (by linarith : 0 ≤ s + y - 1)]
      nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 hy1), sq_nonneg v]
  · rw [max_eq_left (by linarith : 0 ≤ s - 1), max_eq_left (by linarith : 0 ≤ s + y - 1)]
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg v) hy0) (sub_nonneg.2 hv1)) (sub_nonneg.2 hs1)]

/-- Log-concavity bound: `∏ (1 - v a_g) ≥ 1 - vB + v² max(B-1,0)` when `Σ a_g = B ≤ 2`. -/
lemma prod_lower {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ)
    (ha : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ 1) (hB : ∑ g ∈ E, a g ≤ 2) (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    1 - v * (∑ g ∈ E, a g) + v ^ 2 * max ((∑ g ∈ E, a g) - 1) 0 ≤ ∏ g ∈ E, (1 - v * a g) := by
  induction E using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    have hay := ha y (Finset.mem_insert_self y s)
    have has : ∀ g ∈ s, 0 ≤ a g ∧ a g ≤ 1 := fun g hg => ha g (Finset.mem_insert_of_mem hg)
    rw [Finset.sum_insert hy] at hB ⊢
    rw [Finset.prod_insert hy]
    have hs0 : 0 ≤ ∑ g ∈ s, a g := Finset.sum_nonneg fun g hg => (has g hg).1
    have ih' := ih has (by linarith [hay.1])
    have hfac : 0 ≤ 1 - v * a y := by nlinarith [hay.2]
    have := m_step v (∑ g ∈ s, a g) (a y) hv0 hv1 hs0 hay.1 hay.2 (by linarith)
    calc 1 - v * (a y + ∑ g ∈ s, a g) + v ^ 2 * max (a y + ∑ g ∈ s, a g - 1) 0
        = 1 - v * ((∑ g ∈ s, a g) + a y) + v ^ 2 * max ((∑ g ∈ s, a g) + a y - 1) 0 := by
          rw [add_comm (a y) (∑ g ∈ s, a g)]
      _ ≤ (1 - v * a y) * (1 - v * (∑ g ∈ s, a g) + v ^ 2 * max ((∑ g ∈ s, a g) - 1) 0) := this
      _ ≤ (1 - v * a y) * ∏ g ∈ s, (1 - v * a g) := mul_le_mul_of_nonneg_left ih' hfac

lemma int_prod_lower {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ)
    (ha : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ 1) (hB : ∑ g ∈ E, a g ≤ 2) :
    (4 - ∑ g ∈ E, a g) / 6 ≤ ∫ v in (0:ℝ)..1, ∏ g ∈ E, (1 - v * a g) := by
  set B := ∑ g ∈ E, a g
  have hint : (∫ v in (0:ℝ)..1, (1 - v * B + v ^ 2 * (B - 1))) = (4 - B) / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v : ℝ => v - v ^ 2 * B / 2 + v ^ 3 * (B - 1) / 3)
        (1 - x * B + x ^ 2 * (B - 1)) x := by
      intro x _
      have h1 := hasDerivAt_id' x
      have h2 := (hasDerivAt_pow 2 x).mul_const B
      have h3 := (hasDerivAt_pow 3 x).mul_const (B - 1)
      exact ((h1.sub (h2.div_const 2)).add (h3.div_const 3)).congr_deriv (by push_cast; ring)
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    ring
  rw [← hint]
  apply intervalIntegral.integral_mono_on zero_le_one
  · apply Continuous.intervalIntegrable; fun_prop
  · apply Continuous.intervalIntegrable; fun_prop
  intro v hv
  have := prod_lower E a ha hB v hv.1 hv.2
  have hm : v ^ 2 * (B - 1) ≤ v ^ 2 * max (B - 1) 0 :=
    mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg v)
  linarith

noncomputable def Lw (K : ℝ) : ℝ :=
  (2231 / 10000 : ℝ) * (1 - (K - 3/2) + (K - 3/2) ^ 2 / 2 - (K - 3/2) ^ 3 / 6 - 5 / 96 * (K - 3/2) ^ 4)

lemma e2_lower : (0.1353352 : ℝ) ≤ Real.exp (-2) := by
  have h2 := Real.exp_one_lt_d9
  have hy := Real.exp_pos (-2)
  have hm : Real.exp (-2) * (Real.exp 1 * Real.exp 1) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hzu : Real.exp 1 * Real.exp 1 < (2.7182818286 : ℝ) ^ 2 := by
    have := Real.exp_pos 1; nlinarith
  nlinarith [mul_lt_mul_of_pos_left hzu hy]

lemma e15_lower : (2231 / 10000 : ℝ) ≤ Real.exp (-(3/2)) := by
  have hs : Real.exp (-(3/2)) = Real.exp (-2) * Real.exp (1/2) := by
    rw [← Real.exp_add]; norm_num
  have hz : (1.6487 : ℝ) ≤ Real.exp (1/2) := by
    have h1 := Real.exp_one_gt_d9
    have hsq : Real.exp (1/2) * Real.exp (1/2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have hp := Real.exp_pos (1/2)
    nlinarith
  rw [hs]
  nlinarith [e2_lower, Real.exp_pos (-2)]

lemma eK_lower (K : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) : Lw K ≤ Real.exp (-K) := by
  set t := K - 3/2 with ht
  have ht0 : 0 ≤ t := by linarith
  have ht1 : t ≤ 1/2 := by linarith
  have hs : Real.exp (-K) = Real.exp (-(3/2)) * Real.exp (-t) := by
    rw [← Real.exp_add, ht]; congr 1; ring
  have hb := Real.exp_bound (x := -t) (by rw [abs_le]; constructor <;> linarith) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_nonneg ht0] at hb
  norm_num [Nat.factorial] at hb
  have hlow : 1 - t + t ^ 2 / 2 - t ^ 3 / 6 - 5 / 96 * t ^ 4 ≤ Real.exp (-t) := by
    have := (abs_le.1 hb).1; nlinarith
  have hpos : 0 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 - 5 / 96 * t ^ 4 := by
    nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3, pow_nonneg ht0 4, mul_nonneg ht0 (sub_nonneg.2 ht1)]
  unfold Lw; rw [← ht, hs]
  exact mul_le_mul e15_lower hlow hpos (Real.exp_pos _).le

lemma I1_poly (K E : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E) :
    0 ≤ 4 * E - K ^ 2 + 4 * K - 4 := by
  unfold Lw at hE
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), pow_nonneg (sub_nonneg.2 h1) 3,
    pow_nonneg (sub_nonneg.2 h1) 4]

lemma I2_poly (K E : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E) :
    0 ≤ 678 * E * K ^ 2 + 817 * E * K + 678 * E - 50 * K ^ 4 + 250 * K ^ 3 - 200 * K ^ 2 - 139 * K - 678 := by
  have hc : 0 ≤ 678 * K ^ 2 + 817 * K + 678 := by positivity
  have := mul_le_mul_of_nonneg_left hE hc
  unfold Lw at this
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), pow_nonneg (sub_nonneg.2 h1) 2,
    pow_nonneg (sub_nonneg.2 h1) 3, pow_nonneg (sub_nonneg.2 h1) 4, pow_nonneg (sub_nonneg.2 h1) 5,
    pow_nonneg (sub_nonneg.2 h1) 6, mul_nonneg (pow_nonneg (sub_nonneg.2 h1) 2) (sub_nonneg.2 h2)]

lemma I5_poly (K E : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E) :
    0 ≤ 128 * E * K ^ 3 + 176 * E * K ^ 2 - 216 * E * K - 288 * E + 4 * K ^ 5 - 44 * K ^ 4
      + 165 * K ^ 3 - 248 * K ^ 2 - 72 * K + 288 := by
  have hc : 0 ≤ 128 * K ^ 3 + 176 * K ^ 2 - 216 * K - 288 := by nlinarith
  have := mul_le_mul_of_nonneg_left hE hc
  unfold Lw at this
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), pow_nonneg (sub_nonneg.2 h1) 2,
    pow_nonneg (sub_nonneg.2 h1) 3, pow_nonneg (sub_nonneg.2 h1) 4, pow_nonneg (sub_nonneg.2 h1) 5,
    pow_nonneg (sub_nonneg.2 h1) 6, pow_nonneg (sub_nonneg.2 h1) 7,
    mul_nonneg (pow_nonneg (sub_nonneg.2 h1) 2) (sub_nonneg.2 h2)]

lemma I6_poly (K E : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E) :
    0 ≤ 3200 * E * K ^ 3 + 10136 * E * K ^ 2 + 4404 * E * K + 936 * E + 100 * K ^ 5 - 1100 * K ^ 4
      + 4725 * K ^ 3 - 6200 * K ^ 2 - 3468 * K - 936 := by
  have hc : 0 ≤ 3200 * K ^ 3 + 10136 * K ^ 2 + 4404 * K + 936 := by positivity
  have := mul_le_mul_of_nonneg_left hE hc
  unfold Lw at this
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), pow_nonneg (sub_nonneg.2 h1) 2,
    pow_nonneg (sub_nonneg.2 h1) 3, pow_nonneg (sub_nonneg.2 h1) 4, pow_nonneg (sub_nonneg.2 h1) 5,
    pow_nonneg (sub_nonneg.2 h1) 6, pow_nonneg (sub_nonneg.2 h1) 7,
    mul_nonneg (pow_nonneg (sub_nonneg.2 h1) 2) (sub_nonneg.2 h2)]

lemma N_pos (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ 52/100 - 252/100 * p + 3 * p ^ 2 + p ^ 3 / 2 := by
  rcases le_total p (3/10) with h | h
  · nlinarith [sq_nonneg (p - 42/100), pow_nonneg hp0 3]
  · nlinarith [sq_nonneg (p - 42/100), pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3/10) h 3]

lemma edge_key (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ q * (2 + p)) :
    1 - p / 2 ≤ 113/100 * (1 - p) * q ^ 2 + p * q := by
  have h2p : 0 < (2 + p) ^ 2 := by positivity
  have hw2 : 4 ≤ (q * (2 + p)) ^ 2 := by nlinarith
  have hN := N_pos p hp0 hp1
  have h1 : 113/100 * (1 - p) * 4 ≤ 113/100 * (1 - p) * (q * (2 + p)) ^ 2 :=
    mul_le_mul_of_nonneg_left hw2 (by nlinarith)
  have h2 : p * 2 * (2 + p) ≤ p * (q * (2 + p)) * (2 + p) := by
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    exact mul_le_mul_of_nonneg_left hq hp0
  have : (1 - p / 2) * (2 + p) ^ 2 ≤ (113/100 * (1 - p) * q ^ 2 + p * q) * (2 + p) ^ 2 := by
    nlinarith
  exact le_of_mul_le_mul_right this h2p

lemma a_bound (a p : ℝ) (hae : a ≤ Real.exp (-(p / 2))) (ha0 : 0 ≤ a) : a * (1 + p / 2) ≤ 1 := by
  have h1 := Real.add_one_le_exp (p / 2)
  have h2 : Real.exp (-(p / 2)) * Real.exp (p / 2) = 1 := by rw [← Real.exp_add]; simp
  have h3 : a * (1 + p / 2) ≤ a * Real.exp (p / 2) := mul_le_mul_of_nonneg_left (by linarith) ha0
  have h4 : a * Real.exp (p / 2) ≤ Real.exp (-(p / 2)) * Real.exp (p / 2) :=
    mul_le_mul_of_nonneg_right hae (Real.exp_pos _).le
  linarith

lemma edge_P1 (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (hae : a ≤ Real.exp (-(p / 2))) :
    a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2
      ≤ 113/100 * (1 - p) * a ^ 2 + 2 * (a / (1 - p * a / 2) - a) := by
  have hab := a_bound a p hae ha0
  have ha1 : a ≤ 1 := by nlinarith
  set q := 1 - p * a / 2 with hq
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hq2 : 2 ≤ q * (2 + p) := by rw [hq]; nlinarith [mul_nonneg hp0 (sub_nonneg.2 hab)]
  have key := edge_key p q hp0 hp1 hq2
  have e : 113/100 * (1 - p) * a ^ 2 + 2 * (a / q - a) - (a / q - a * (1 - a) / q ^ 2)
      = a ^ 2 * (113/100 * (1 - p) * q ^ 2 + p * q - (1 - p / 2)) / q ^ 2 := by
    field_simp
    rw [hq]; ring
  have : 0 ≤ a ^ 2 * (113/100 * (1 - p) * q ^ 2 + p * q - (1 - p / 2)) / q ^ 2 := by
    apply div_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (sq_nonneg q)
  linarith

lemma edge_P2 (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (1 - p) * a ^ 2 - (a / (1 - p * a / 2) - a)
      ≤ (1 - p) * (a / (1 - p * a / 2) - a * (1 - a) / (1 - p * a / 2) ^ 2) := by
  set q := 1 - p * a / 2 with hq
  have hpa : p * a ≤ 1 := by nlinarith
  have hq0 : 0 < q := by rw [hq]; nlinarith
  have hq1 : q ≤ 1 := by rw [hq]; nlinarith [mul_nonneg hp0 ha0]
  have e1 : a / q - a * (1 - a) / q ^ 2 = a ^ 2 * (1 - p / 2) / q ^ 2 := by
    field_simp; rw [hq]; ring
  have e2 : a / q - a = p * a ^ 2 / 2 / q := by
    field_simp; rw [hq]; ring
  rw [e1, e2]
  have h1 : a ^ 2 * (1 - p / 2) ≤ a ^ 2 * (1 - p / 2) / q ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have : q ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg a) (by linarith : (0:ℝ) ≤ 1 - p / 2)]
  -- want: r a² − p a²/(2q) ≤ r a²(1−p/2)/q²
  have h4 : (1 - p) * (a ^ 2 * (1 - p / 2)) ≤ (1 - p) * (a ^ 2 * (1 - p / 2) / q ^ 2) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have h5 : p * a ^ 2 / 2 ≤ p * a ^ 2 / 2 / q := by
    rw [le_div_iff₀ hq0]; nlinarith [mul_nonneg hp0 (sq_nonneg a)]
  nlinarith [mul_nonneg (mul_nonneg hp0 hp0) (sq_nonneg a), mul_nonneg hp0 (sq_nonneg a)]

/-- the U-, x-, P- reductions of the final inequality -/
noncomputable def Ff (K R x U j0 j1 j2 c : ℝ) : ℝ :=
  ((4 - K + x) * (R - x) + U) / 6 - j0 + x * (j0 + j1) - (113/100 * U + 2 * x) * (j1 + j2)
    + c * j1 * (U - x)

noncomputable def H0f (K j0 j1 j2 P : ℝ) : ℝ :=
  (4 - K + P / 2) * (K - P - P / 2) / 6 - j0 + P / 2 * (j0 + j1 - 2 * (j1 + j2) - 2/3 * j1)

noncomputable def HRf (K j0 j1 j2 P : ℝ) : ℝ :=
  ((4 - K + P / 2) * (K - P - P / 2) + (K - P)) / 6 - j0 + P / 2 * (j0 + j1)
    - (113/100 * (K - P) + 2 * (P / 2)) * (j1 + j2) + j1 - 2/3 * j1 * (P / 2)

lemma chord_nonneg (H : ℝ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hid : ∀ P, H P * T = (T - P) * H 0 + P * H T + T * P * (T - P) / 8)
    (h0 : 0 ≤ H 0) (hT' : 0 ≤ H T) (P : ℝ) (hP0 : 0 ≤ P) (hPT : P ≤ T) : 0 ≤ H P := by
  rcases hT.lt_or_eq with hT | hT
  · have := hid P
    have : 0 ≤ H P * T := by
      rw [this]
      have := mul_nonneg (mul_nonneg hT.le hP0) (sub_nonneg.2 hPT)
      have := mul_nonneg (sub_nonneg.2 hPT) h0
      have := mul_nonneg hP0 hT'
      linarith
    exact nonneg_of_mul_nonneg_left this hT
  · subst hT
    have : P = 0 := le_antisymm hPT hP0
    rw [this]; exact h0

lemma final_alg (K R x U j0 j1 j2 c : ℝ) (hR1 : 3/2 ≤ R) (hRK : R ≤ K) (hK2 : K ≤ 2)
    (hx0 : 0 ≤ x) (hxm : x ≤ (K - R) / 2) (hU0 : 0 ≤ U) (hUR : U ≤ R)
    (hj1 : 0 ≤ j1) (hcR : c * R = 1) (hc23 : c ≤ 2/3)
    (hS : 0 ≤ (5 - K) / 6 - 113/100 * (j1 + j2))
    (hI1 : 0 ≤ (4 - K) / 4 - j0)
    (hI2 : 0 ≤ 3/2 * ((5 - K) / 6 - 113/100 * (j1 + j2)) - j0 + j1)
    (hI5 : 0 ≤ H0f K j0 j1 j2 (K - 3/2)) (hI6 : 0 ≤ HRf K j0 j1 j2 (K - 3/2)) :
    0 ≤ Ff K R x U j0 j1 j2 c := by
  have hRpos : 0 < R := by linarith
  have hT : 0 ≤ K - 3/2 := by linarith
  have hP0 : 0 ≤ K - R := by linarith
  have hPT : K - R ≤ K - 3/2 := by linarith
  -- H0, HR nonneg at P = K - R
  have hH0 : 0 ≤ H0f K j0 j1 j2 (K - R) := by
    apply chord_nonneg (H0f K j0 j1 j2) (K - 3/2) hT _ _ hI5 _ hP0 hPT
    · intro P; unfold H0f; ring
    · unfold H0f; nlinarith
  have hHR : 0 ≤ HRf K j0 j1 j2 (K - R) := by
    apply chord_nonneg (HRf K j0 j1 j2) (K - 3/2) hT _ _ hI6 _ hP0 hPT
    · intro P; unfold HRf; ring
    · unfold HRf; nlinarith
  set m := (K - R) / 2 with hm
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hcj : c * j1 * m ≤ 2/3 * j1 * m := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc23 hj1) hm0
  -- U = 0 slice
  have hG0 : 0 ≤ Ff K R x 0 j0 j1 j2 c := by
    have h0 : 0 ≤ Ff K R 0 0 j0 j1 j2 c := by
      unfold Ff; nlinarith
    have hmm : 0 ≤ Ff K R m 0 j0 j1 j2 c := by
      have : Ff K R m 0 j0 j1 j2 c - H0f K j0 j1 j2 (K - R) = 2/3 * j1 * m - c * j1 * m := by
        unfold Ff H0f; rw [hm]; ring
      linarith
    have hid : Ff K R x 0 j0 j1 j2 c * m
        = (m - x) * Ff K R 0 0 j0 j1 j2 c + x * Ff K R m 0 j0 j1 j2 c + m * x * (m - x) / 6 := by
      unfold Ff; ring
    rcases hm0.lt_or_eq with hmp | hmz
    · have : 0 ≤ Ff K R x 0 j0 j1 j2 c * m := by
        rw [hid]
        have := mul_nonneg (sub_nonneg.2 hxm) h0
        have := mul_nonneg hx0 hmm
        have := mul_nonneg (mul_nonneg hmp.le hx0) (sub_nonneg.2 hxm)
        linarith
      exact nonneg_of_mul_nonneg_left this hmp
    · have : x = 0 := le_antisymm (by linarith) hx0
      rw [this]; exact h0
  -- U = R slice
  have hGR : 0 ≤ Ff K R x R j0 j1 j2 c := by
    have h0 : 0 ≤ Ff K R 0 R j0 j1 j2 c := by
      have : Ff K R 0 R j0 j1 j2 c = R * ((5 - K) / 6 - 113/100 * (j1 + j2)) - j0 + j1 := by
        unfold Ff; linear_combination j1 * hcR
      rw [this]; nlinarith
    have hmm : 0 ≤ Ff K R m R j0 j1 j2 c := by
      have : Ff K R m R j0 j1 j2 c - HRf K j0 j1 j2 (K - R) = 2/3 * j1 * m - c * j1 * m := by
        unfold Ff HRf; rw [hm]; linear_combination j1 * hcR
      linarith
    have hid : Ff K R x R j0 j1 j2 c * m
        = (m - x) * Ff K R 0 R j0 j1 j2 c + x * Ff K R m R j0 j1 j2 c + m * x * (m - x) / 6 := by
      unfold Ff; ring
    rcases hm0.lt_or_eq with hmp | hmz
    · have : 0 ≤ Ff K R x R j0 j1 j2 c * m := by
        rw [hid]
        have := mul_nonneg (sub_nonneg.2 hxm) h0
        have := mul_nonneg hx0 hmm
        have := mul_nonneg (mul_nonneg hmp.le hx0) (sub_nonneg.2 hxm)
        linarith
      exact nonneg_of_mul_nonneg_left this hmp
    · have : x = 0 := le_antisymm (by linarith) hx0
      rw [this]; exact h0
  have hid : Ff K R x U j0 j1 j2 c * R = (R - U) * Ff K R x 0 j0 j1 j2 c + U * Ff K R x R j0 j1 j2 c := by
    unfold Ff; ring
  have : 0 ≤ Ff K R x U j0 j1 j2 c * R := by
    rw [hid]
    have := mul_nonneg (sub_nonneg.2 hUR) hG0
    have := mul_nonneg hU0 hGR
    linarith
  exact nonneg_of_mul_nonneg_left this hRpos

lemma CBedge (a p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    a ≤ a / (1 - p * a / 2) ∧ p * a * a ≤ 2 * (a / (1 - p * a / 2) - a) ∧
    a / (1 - p * a / 2) - a ≤ p * (a / (1 - p * a / 2)) / 2 ∧
    0 ≤ a * (1 - a) / (1 - p * a / 2) ^ 2 := by
  have hpa : 0 ≤ p * a := mul_nonneg hp0 ha0
  have hpa1 : p * a ≤ 1 := by nlinarith
  have hq : 0 < 1 - p * a / 2 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hq]; nlinarith
  · have : a + p * a * a / 2 ≤ a / (1 - p * a / 2) := by
      rw [le_div_iff₀ hq]; nlinarith [mul_nonneg hpa (mul_nonneg hpa ha0)]
    linarith
  · have : a / (1 - p * a / 2) * (1 - p / 2) ≤ a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]; nlinarith [mul_nonneg hpa (sub_nonneg.2 ha1)]
    nlinarith
  · apply div_nonneg (mul_nonneg ha0 (by linarith)) (sq_nonneg _)

lemma S_poly (K E : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E) :
    0 ≤ 678 * E * K ^ 2 + 1017 * E * K + 678 * E - 50 * K ^ 4 + 250 * K ^ 3 - 339 * K - 678 := by
  have hc : 0 ≤ 678 * K ^ 2 + 1017 * K + 678 := by positivity
  have := mul_le_mul_of_nonneg_left hE hc
  unfold Lw at this
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2), pow_nonneg (sub_nonneg.2 h1) 2,
    pow_nonneg (sub_nonneg.2 h1) 3, pow_nonneg (sub_nonneg.2 h1) 4, pow_nonneg (sub_nonneg.2 h1) 5,
    pow_nonneg (sub_nonneg.2 h1) 6, mul_nonneg (pow_nonneg (sub_nonneg.2 h1) 2) (sub_nonneg.2 h2)]

lemma one_d (K E j0 j1 j2 : ℝ) (h1 : 3/2 ≤ K) (h2 : K ≤ 2) (hE : Lw K ≤ E)
    (hj0 : K * j0 = 1 - E) (hj1 : K * j1 = j0 - E) (hj2 : K * j2 = 2 * j1 - E) :
    0 ≤ (5 - K) / 6 - 113/100 * (j1 + j2) ∧ 0 ≤ (4 - K) / 4 - j0 ∧
    0 ≤ 3/2 * ((5 - K) / 6 - 113/100 * (j1 + j2)) - j0 + j1 ∧
    0 ≤ H0f K j0 j1 j2 (K - 3/2) ∧ 0 ≤ HRf K j0 j1 j2 (K - 3/2) := by
  have hK : 0 < K := by linarith
  have hK3 : 0 < K ^ 3 := by positivity
  have e0 : j0 = (1 - E) / K := by field_simp; linarith
  have e1 : j1 = (1 - E - K * E) / K ^ 2 := by
    field_simp; linear_combination K * hj1 + hj0
  have e2 : j2 = (2 - 2 * E - 2 * K * E - K ^ 2 * E) / K ^ 3 := by
    field_simp; linear_combination K ^ 2 * hj2 + 2 * K * hj1 + 2 * hj0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : K ^ 3 * ((5 - K) / 6 - 113/100 * (j1 + j2)) =
        (678 * E * K ^ 2 + 1017 * E * K + 678 * E - 50 * K ^ 4 + 250 * K ^ 3 - 339 * K - 678) / 300 := by
      rw [e1, e2]; field_simp; ring
    have h := S_poly K E h1 h2 hE
    exact (mul_nonneg_iff_of_pos_left hK3).1 (by rw [this]; positivity)
  · have : K * ((4 - K) / 4 - j0) = (4 * E - K ^ 2 + 4 * K - 4) / 4 := by
      rw [e0]; field_simp; ring
    have h := I1_poly K E h1 h2 hE
    exact (mul_nonneg_iff_of_pos_left hK).1 (by rw [this]; positivity)
  · have : K ^ 3 * (3/2 * ((5 - K) / 6 - 113/100 * (j1 + j2)) - j0 + j1) =
        (678 * E * K ^ 2 + 817 * E * K + 678 * E - 50 * K ^ 4 + 250 * K ^ 3 - 200 * K ^ 2 - 139 * K - 678) / 200 := by
      rw [e0, e1, e2]; field_simp; ring
    have h := I2_poly K E h1 h2 hE
    exact (mul_nonneg_iff_of_pos_left hK3).1 (by rw [this]; positivity)
  · have : K ^ 3 * H0f K j0 j1 j2 (K - 3/2) =
        (128 * E * K ^ 3 + 176 * E * K ^ 2 - 216 * E * K - 288 * E + 4 * K ^ 5 - 44 * K ^ 4
          + 165 * K ^ 3 - 248 * K ^ 2 - 72 * K + 288) / 96 := by
      unfold H0f; rw [e0, e1, e2]; field_simp; ring
    have h := I5_poly K E h1 h2 hE
    exact (mul_nonneg_iff_of_pos_left hK3).1 (by rw [this]; positivity)
  · have : K ^ 3 * HRf K j0 j1 j2 (K - 3/2) =
        (3200 * E * K ^ 3 + 10136 * E * K ^ 2 + 4404 * E * K + 936 * E + 100 * K ^ 5 - 1100 * K ^ 4
          + 4725 * K ^ 3 - 6200 * K ^ 2 - 3468 * K - 936) / 2400 := by
      unfold HRf; rw [e0, e1, e2]; field_simp; ring
    have h := I6_poly K E h1 h2 hE
    exact (mul_nonneg_iff_of_pos_left hK3).1 (by rw [this]; positivity)

end OfflineStochMatch.Attenuation.MidProof

open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.MidProof in
theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ)
    (hp : ∀ f ∈ D, 0 ≤ p f ∧ p f ≤ 1)
    (ha : ∀ f ∈ D, 0 ≤ a f ∧ a f ≤ Real.exp (-(p f / 2)))
    (R c K Θ : ℝ)
    (hR : R = ∑ f ∈ D, (1 - p f) * (a f / (1 - p f * a f / 2)))
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ f ∈ D, a f / (1 - p f * a f / 2))
    (hΘ : Θ = c * R)
    (hbud : ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 9 / 5) :
    0 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g))
      - Θ * (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)))
      + ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K))))) := by
  rcases le_total R (3 / 2) with hlow | hhigh
  · exact side_lc_two_core D a p hp ha R c K Θ hR hc hK hΘ hbud hlow
  have hRpos : 0 < R := by linarith
  have hc1 : c = 1 / R := by rw [hc, if_neg (by linarith)]
  have hcR : c * R = 1 := by rw [hc1]; field_simp
  have hΘ1 : Θ = 1 := by rw [hΘ, hcR]
  subst hΘ1
  have hc0 : 0 ≤ c := by rw [hc1]; positivity
  have hc23 : c ≤ 2 / 3 := by
    rw [hc1, div_le_iff₀ hRpos]; linarith
  rw [int_Ps, int_Ps1, int_Ph1, int_psi]
  have ha1 : ∀ f ∈ D, a f ≤ 1 := fun f hf =>
    (ha f hf).2.trans (Real.exp_le_one_iff.2 (by linarith [(hp f hf).1]))
  have hE := fun f (hf : f ∈ D) =>
    CBedge (a f) (p f) (hp f hf).1 (hp f hf).2 (ha f hf).1 (ha1 f hf)
  set A := ∑ g ∈ D, a g with hA_def
  have hKR : K - R = ∑ f ∈ D, p f * (a f / (1 - p f * a f / 2)) := by
    rw [hK, hR, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro f _; ring
  have hKA : K - A = ∑ f ∈ D, (a f / (1 - p f * a f / 2) - a f) := by
    rw [hK, hA_def, ← Finset.sum_sub_distrib]
  have hKR0 : 0 ≤ K - R := by
    rw [hKR]; exact Finset.sum_nonneg fun f hf =>
      mul_nonneg (hp f hf).1 (le_trans (ha f hf).1 (hE f hf).1)
  have hKA0 : 0 ≤ K - A := by
    rw [hKA]; exact Finset.sum_nonneg fun f hf => sub_nonneg.2 (hE f hf).1
  have hxP : K - A ≤ (K - R) / 2 := by
    rw [hKA, hKR, Finset.sum_div]; exact Finset.sum_le_sum fun f hf => (hE f hf).2.2.1
  have hK2 : K ≤ 2 := by
    have : (1 - c) * R = R - 1 := by rw [sub_mul, hcR]; ring
    rw [this, ← hKR] at hbud; linarith
  have hA2 : A ≤ 2 := by linarith
  -- Term 1
  set Ra := ∑ f ∈ D, (1 - p f) * a f with hRa
  set U := ∑ f ∈ D, (1 - p f) * a f ^ 2 with hU
  have hT1 : ((4 - A) * Ra + U) / 6 ≤ 1 - ∏ g ∈ D, (1 - a g)
      - (∑ f ∈ D, p f * a f * ∫ v in (0 : ℝ)..1, ∏ g ∈ D.erase f, (1 - v * a g)) := by
    rw [prod_ftc D a, ← Finset.sum_sub_distrib]
    have e : ((4 - A) * Ra + U) / 6 = ∑ f ∈ D, (1 - p f) * a f * ((4 - (A - a f)) / 6) := by
      rw [hRa, hU, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
      apply Finset.sum_congr rfl; intro f _; ring
    rw [e]
    apply Finset.sum_le_sum
    intro f hf
    have hsum : ∑ g ∈ D.erase f, a g = A - a f := Finset.sum_erase_eq_sub hf
    have hl := int_prod_lower (D.erase f) a
      (fun g hg => ⟨(ha g (Finset.mem_of_mem_erase hg)).1, ha1 g (Finset.mem_of_mem_erase hg)⟩)
      (by rw [hsum]; linarith [(ha f hf).1])
    rw [hsum] at hl
    have hra : 0 ≤ (1 - p f) * a f := mul_nonneg (by linarith [(hp f hf).2]) (ha f hf).1
    have := mul_le_mul_of_nonneg_left hl hra
    linarith
  have hRa_ge : R - (K - A) ≤ Ra := by
    have : R - Ra ≤ K - A := by
      rw [hR, hRa, hKA, ← Finset.sum_sub_distrib]
      apply Finset.sum_le_sum; intro f hf
      have h1 := (hE f hf).1
      nlinarith [(hp f hf).1, (hp f hf).2]
    linarith
  have hU0 : 0 ≤ U := Finset.sum_nonneg fun f hf =>
    mul_nonneg (by linarith [(hp f hf).2]) (sq_nonneg _)
  have hUR : U ≤ R := by
    rw [hU, hR]; apply Finset.sum_le_sum; intro f hf
    apply mul_le_mul_of_nonneg_left _ (by linarith [(hp f hf).2])
    have := (hE f hf).1
    nlinarith [(ha f hf).1, ha1 f hf]
  -- corrections
  have j0K := J_nonneg 0 K
  have j1K := J_nonneg 1 K
  have j2K := J_nonneg 2 K
  have hcorr : (K - A) * (J 0 K + J 1 K) - (113/100 * U + 2 * (K - A)) * (J 1 K + J 2 K)
      + c * J 1 K * (U - (K - A)) ≤
      ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + 1 * J 1 K)
        - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          ((J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K)) := by
    have e : (K - A) * (J 0 K + J 1 K) - (113/100 * U + 2 * (K - A)) * (J 1 K + J 2 K)
        + c * J 1 K * (U - (K - A)) = ∑ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + J 1 K)
          - (113/100 * ((1 - p f) * a f ^ 2) + 2 * (a f / (1 - p f * a f / 2) - a f)) * (J 1 K + J 2 K)
          + c * J 1 K * ((1 - p f) * a f ^ 2 - (a f / (1 - p f * a f / 2) - a f))) := by
      have hpt : ∀ f ∈ D, ((a f / (1 - p f * a f / 2) - a f) * (J 0 K + J 1 K)
          - (113/100 * ((1 - p f) * a f ^ 2) + 2 * (a f / (1 - p f * a f / 2) - a f)) * (J 1 K + J 2 K)
          + c * J 1 K * ((1 - p f) * a f ^ 2 - (a f / (1 - p f * a f / 2) - a f)))
          = (J 0 K + J 1 K - 2 * (J 1 K + J 2 K) - c * J 1 K) * (a f / (1 - p f * a f / 2) - a f)
            + (c * J 1 K - 113/100 * (J 1 K + J 2 K)) * ((1 - p f) * a f ^ 2) := by
        intro f _; ring
      rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hKA, ← hU]
      ring
    rw [e]
    apply Finset.sum_le_sum
    intro f hf
    have P1 := edge_P1 (a f) (p f) (hp f hf).1 (hp f hf).2 (ha f hf).1 (ha f hf).2
    have P2 := edge_P2 (a f) (p f) (hp f hf).1 (hp f hf).2 (ha f hf).1 (ha1 f hf)
    have hS : 0 ≤ J 1 K + J 2 K := by linarith
    have hcj : 0 ≤ c * J 1 K := mul_nonneg hc0 j1K
    have i1 := mul_le_mul_of_nonneg_right P1 hS
    have i2 := mul_le_mul_of_nonneg_left P2 hcj
    have : (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
          ((J 1 K + 1 * J 2 K) - c * (1 - p f) * J 1 K)
        = (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) * (J 1 K + J 2 K)
          - c * J 1 K * ((1 - p f) * (a f / (1 - p f * a f / 2)
              - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2)) := by ring
    rw [this]
    linarith
  -- 1D facts
  have hK15 : 3 / 2 ≤ K := by linarith
  have hJ0 := J_zero K
  have hJ1 := J_succ K 0
  have hJ2 := J_succ K 1
  simp only [Nat.cast_zero, zero_add, one_mul] at hJ1
  norm_num at hJ2
  obtain ⟨hS, hI1, hI2, hI5, hI6⟩ := one_d K (Real.exp (-K)) (J 0 K) (J 1 K) (J 2 K) hK15 hK2
    (eK_lower K hK15 hK2) hJ0 (by linarith) (by linarith)
  have hF := final_alg K R (K - A) U (J 0 K) (J 1 K) (J 2 K) c hhigh (by linarith) hK2 hKA0 hxP
    hU0 hUR j1K hcR hc23 hS hI1 hI2 hI5 hI6
  unfold Ff at hF
  have hprod : (4 - A) * (R - (K - A)) ≤ (4 - A) * Ra :=
    mul_le_mul_of_nonneg_left hRa_ge (by linarith)
  have e4 : 4 - K + (K - A) = 4 - A := by ring
  rw [e4] at hF
  simp only [one_mul] at hcorr ⊢
  linarith
