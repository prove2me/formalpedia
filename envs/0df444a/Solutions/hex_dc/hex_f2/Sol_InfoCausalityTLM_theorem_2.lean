-- Prove2me | solution 1 for InfoCausalityTLM.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:55:10.045204+00:00
-- url     : https://prove2.me/submissions/26f86e40-6f88-4fbc-b904-e4c1dda53d44

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_1a.hex_cd.Def_InfoCausalityTLM_MacroLocal
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Theorems.hex_36.hex_bc.Thm_InfoCausalityTLM_eq_A26_A27
import Theorems.hex_db.hex_f7.Thm_InfoCausalityTLM_eq_9_10
import Theorems.hex_b7.hex_3a.Thm_InfoCausalityTLM_eq_11_12

namespace InfoCausalityTLM

open Filter
open scoped Topology

theorem probabilityA (P : Behaviour) (hP : IsNSBox P) (a x y : Fin 2) :
    (∑ b, P a b x y) = margA P a x := by
  fin_cases y
  · rfl
  · exact (hP.noSignalingA a x).symm

theorem probabilityB (P : Behaviour) (hP : IsNSBox P) (b x y : Fin 2) :
    (∑ a, P a b x y) = margB P b y := by
  fin_cases x
  · rfl
  · exact (hP.noSignalingB b y).symm

theorem margA_sum (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x = 1 := hP.normalized x 0

theorem margB_sum (P : Behaviour) (hP : IsNSBox P) (y : Fin 2) :
    ∑ b, margB P b y = 1 := by
  unfold margB
  rw [Finset.sum_comm]
  exact hP.normalized 0 y

theorem margA_nonneg (P : Behaviour) (hP : IsNSBox P) (a x : Fin 2) :
    0 ≤ margA P a x := Finset.sum_nonneg fun b _ => hP.nonneg a b x 0

theorem margB_pos (P : Behaviour) (hP : IsNSBox P) (hB : ∀ y, |corrB P y| < 1)
    (b y : Fin 2) : 0 < margB P b y := by
  have hsum := margB_sum P hP y
  have hb := abs_lt.mp (hB y)
  simp only [corrB, Fin.sum_univ_two] at hb
  norm_num [sgn] at hb
  rw [Fin.sum_univ_two] at hsum
  fin_cases b
  · change 0 < margB P 0 y
    linarith [hb.1]
  · change 0 < margB P 1 y
    linarith [hb.2]

theorem variance_pos {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  rw [← sq_abs]
  have := abs_nonneg s
  nlinarith

theorem corrA_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrA P x = (P 0 0 x y + P 0 1 x y) - (P 1 0 x y + P 1 1 x y) := by
  simp only [corrA, ← probabilityA P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrB_entries (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrB P y = (P 0 0 x y + P 1 0 x y) - (P 0 1 x y + P 1 1 x y) := by
  simp only [corrB, ← probabilityB P hP _ x y, Fin.sum_univ_two]
  norm_num [sgn] <;> ring

theorem corrAB_entries (P : Behaviour) (x y : Fin 2) :
    corrAB P x y = P 0 0 x y - P 0 1 x y - P 1 0 x y + P 1 1 x y := by
  have h : (1 : Fin 2) + 1 = 0 := by decide
  norm_num [corrAB, Fin.sum_univ_two, h, sgn]
  <;> ring

theorem abs_D_le_one (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (x y : Fin 2) : |D P x y| ≤ 1 := by
  have ha := variance_pos (hnd.1 x)
  have hb := variance_pos (hnd.2 y)
  have hr := mul_pos ha hb
  have hcov :
      (corrAB P x y - corrA P x * corrB P y) ^ 2 ≤
        (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
    rw [corrA_entries P hP x y, corrB_entries P hP x y, corrAB_entries]
    let a := P 0 0 x y
    let b := P 0 1 x y
    let c := P 1 0 x y
    let d := P 1 1 x y
    change (a - b - c + d - (a + b - (c + d)) * (a + c - (b + d))) ^ 2 ≤
      (1 - (a + b - (c + d)) ^ 2) * (1 - (a + c - (b + d)) ^ 2)
    have hs : a + b + (c + d) = 1 := by simpa [Fin.sum_univ_two, a, b, c, d] using hP.normalized x y
    have hsum : a + b + c + d = 1 := by linarith
    have hvarianceA : 1 - (a + b - (c + d)) ^ 2 = 4 * ((a + b) * (c + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hvarianceB : 1 - (a + c - (b + d)) ^ 2 = 4 * ((a + c) * (b + d)) := by
      linear_combination -(a + b + c + d + 1) * hsum
    have hcovariance :
        a - b - c + d - (a + b - (c + d)) * (a + c - (b + d)) = 4 * (a*d - b*c) := by
      linear_combination -(a - b - c + d) * hsum
    rw [hvarianceA, hvarianceB, hcovariance]
    have hcalc :
        (4 * ((a + b) * (c + d))) * (4 * ((a + c) * (b + d))) - (4 * (a*d - b*c)) ^ 2 =
          16 * (a*b*c + a*b*d + a*c*d + b*c*d) * (a+b+c+d) := by ring
    rw [hsum, mul_one] at hcalc
    have ha' : 0 ≤ a := hP.nonneg 0 0 x y
    have hb' : 0 ≤ b := hP.nonneg 0 1 x y
    have hc' : 0 ≤ c := hP.nonneg 1 0 x y
    have hd' : 0 ≤ d := hP.nonneg 1 1 x y
    have hn : 0 ≤ 16 * (a*b*c + a*b*d + a*c*d + b*c*d) := by positivity
    linarith
  rw [D, abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hr),
    one_mul]
  have hs := Real.sq_sqrt hr.le
  rw [← sq_abs] at hcov
  nlinarith [abs_nonneg (corrAB P x y - corrA P x * corrB P y), Real.sqrt_nonneg
    ((1 - corrA P x ^ 2) * (1 - corrB P y ^ 2))]

end InfoCausalityTLM

namespace InfoCausalityTLM

theorem covariance_sq_le (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    (corrAB P x y - corrA P x * corrB P y) ^ 2 ≤
        (1 - corrA P x ^ 2) * (1 - corrB P y ^ 2) := by
  rw [corrA_entries P hP x y, corrB_entries P hP x y, corrAB_entries]
  let a := P 0 0 x y
  let b := P 0 1 x y
  let c := P 1 0 x y
  let d := P 1 1 x y
  change (a - b - c + d - (a + b - (c + d)) * (a + c - (b + d))) ^ 2 ≤
    (1 - (a + b - (c + d)) ^ 2) * (1 - (a + c - (b + d)) ^ 2)
  have hs : a + b + (c + d) = 1 := by simpa [Fin.sum_univ_two, a, b, c, d] using hP.normalized x y
  have hsum : a + b + c + d = 1 := by linarith
  have hvarianceA : 1 - (a + b - (c + d)) ^ 2 = 4 * ((a + b) * (c + d)) := by
    linear_combination -(a + b + c + d + 1) * hsum
  have hvarianceB : 1 - (a + c - (b + d)) ^ 2 = 4 * ((a + c) * (b + d)) := by
    linear_combination -(a + b + c + d + 1) * hsum
  have hcovariance :
      a - b - c + d - (a + b - (c + d)) * (a + c - (b + d)) = 4 * (a*d - b*c) := by
    linear_combination -(a - b - c + d) * hsum
  rw [hvarianceA, hvarianceB, hcovariance]
  have hcalc :
      (4 * ((a + b) * (c + d))) * (4 * ((a + c) * (b + d))) - (4 * (a*d - b*c)) ^ 2 =
        16 * (a*b*c + a*b*d + a*c*d + b*c*d) * (a+b+c+d) := by ring
  rw [hsum, mul_one] at hcalc
  have ha' : 0 ≤ a := hP.nonneg 0 0 x y
  have hb' : 0 ≤ b := hP.nonneg 0 1 x y
  have hc' : 0 ≤ c := hP.nonneg 1 0 x y
  have hd' : 0 ≤ d := hP.nonneg 1 1 x y
  have hn : 0 ≤ 16 * (a*b*c + a*b*d + a*c*d + b*c*d) := by positivity
  linarith

theorem corrA_abs_le (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) : |corrA P x| ≤ 1 := by
  have ha := margA_nonneg P hP 0 x
  have hb := margA_nonneg P hP 1 x
  have hs := margA_sum P hP x
  rw [Fin.sum_univ_two] at hs
  simp only [corrA, Fin.sum_univ_two]
  norm_num [sgn]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem corrB_abs_le (P : Behaviour) (hP : IsNSBox P) (y : Fin 2) : |corrB P y| ≤ 1 := by
  have ha : 0 ≤ margB P 0 y := Finset.sum_nonneg fun a _ => hP.nonneg a 0 0 y
  have hb : 0 ≤ margB P 1 y := Finset.sum_nonneg fun a _ => hP.nonneg a 1 0 y
  have hs := margB_sum P hP y
  rw [Fin.sum_univ_two] at hs
  simp only [corrB, Fin.sum_univ_two]
  norm_num [sgn]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem variance_nonneg {x : ℝ} (h : |x| ≤ 1) : 0 ≤ 1 - x^2 := by
  rw [← sq_abs]
  nlinarith [abs_nonneg x]

theorem covariance_factor (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) :
    corrAB P x y - corrA P x * corrB P y =
      Real.sqrt (1-corrA P x^2) * Real.sqrt (1-corrB P y^2) * D P x y := by
  have hA := variance_nonneg (corrA_abs_le P hP x)
  have hB := variance_nonneg (corrB_abs_le P hP y)
  let r := (1-corrA P x^2)*(1-corrB P y^2)
  have hr : 0 ≤ r := mul_nonneg hA hB
  rw [← Real.sqrt_mul hA]
  change _ = Real.sqrt r * D P x y
  rcases hr.eq_or_lt with he | hp
  · have hcov := covariance_sq_le P hP x y
    change _ ≤ r at hcov
    rw [← he] at hcov
    have hz : corrAB P x y - corrA P x * corrB P y = 0 := by nlinarith
    simp [← he, hz]
  · unfold D
    change _ = Real.sqrt r * (_ / Real.sqrt r)
    rw [mul_comm (Real.sqrt r), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hp).ne']

theorem abs_D_le_of_box (P : Behaviour) (hP : IsNSBox P) (x y : Fin 2) : |D P x y| ≤ 1 := by
  have hA := variance_nonneg (corrA_abs_le P hP x)
  have hB := variance_nonneg (corrB_abs_le P hP y)
  let r := (1-corrA P x^2)*(1-corrB P y^2)
  have hr : 0 ≤ r := mul_nonneg hA hB
  unfold D
  change |(corrAB P x y - corrA P x * corrB P y) / Real.sqrt r| ≤ 1
  rcases hr.eq_or_lt with he | hp
  · simp [← he]
  · rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_le_iff₀ (Real.sqrt_pos.2 hp),
      one_mul]
    have h := covariance_sq_le P hP x y
    change _ ≤ r at h
    rw [← sq_abs] at h
    nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg r,
      abs_nonneg (corrAB P x y - corrA P x * corrB P y)]

theorem normalized_of_degenerateA (P : Behaviour) (x : Fin 2)
    (hx : 1 - corrA P x^2 = 0) (y : Fin 2) : D P x y = 0 := by simp [D,hx]

theorem normalized_of_degenerateB (P : Behaviour) (y : Fin 2)
    (hy : 1 - corrB P y^2 = 0) (x : Fin 2) : D P x y = 0 := by simp [D,hy]

theorem correlation_gram_data (a b c d : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (h : |a*c-b*d| ≤ Real.sqrt (1-a^2)*Real.sqrt (1-c^2) +
      Real.sqrt (1-b^2)*Real.sqrt (1-d^2)) :
    ∃ u s y₀ z₀ y₁ z₁ : ℝ,
      u^2+s^2=1 ∧ u*a+s*y₀=c ∧ u*b+s*y₁=d ∧
      a^2+y₀^2+z₀^2=1 ∧ b^2+y₁^2+z₁^2=1 := by
  let A := Real.sqrt (1-a^2)*Real.sqrt (1-c^2)
  let B := Real.sqrt (1-b^2)*Real.sqrt (1-d^2)
  let u := max (-1) (max (a*c-A) (b*d-B))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hac : |a*c| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ ha (abs_nonneg _) hc
  have hbd : |b*d| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ hb (abs_nonneg _) hd
  have hu1 : u ≤ 1 := by
    exact max_le (by norm_num) (max_le (by linarith [(abs_le.mp hac).2])
      (by linarith [(abs_le.mp hbd).2]))
  have hu0 : -1 ≤ u := le_max_left _ _
  have h1 : |u-a*c| ≤ A := by
    change |a*c-b*d| ≤ A+B at h
    have hup : u ≤ a*c+A := max_le (by linarith [(abs_le.mp hac).1])
      (max_le (by linarith) (by linarith [(abs_le.mp h).1]))
    have hlower : a*c-A ≤ u := (le_max_left _ _).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |u-b*d| ≤ B := by
    change |a*c-b*d| ≤ A+B at h
    have hup : u ≤ b*d+B := max_le (by linarith [(abs_le.mp hbd).1])
      (max_le (by linarith [(abs_le.mp h).2]) (by linarith))
    have hlower : b*d-B ≤ u := (le_max_right _ _).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let s := Real.sqrt (1-u^2)
  have hss : s^2 = 1-u^2 := Real.sq_sqrt (variance_nonneg (abs_le.mpr ⟨hu0,hu1⟩))
  have hmake (a c : ℝ) (ha : |a| ≤ 1) (hc : |c| ≤ 1)
      (h : |u-a*c| ≤ Real.sqrt (1-a^2)*Real.sqrt (1-c^2)) :
      ∃ y z : ℝ, u*a+s*y=c ∧ a^2+y^2+z^2=1 := by
    have hsquared : (u-a*c)^2 ≤ (1-a^2)*(1-c^2) := by
      rw [← sq_abs, ← Real.sq_sqrt (variance_nonneg ha), ← Real.sq_sqrt (variance_nonneg hc),
        ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have hdiff : (c-u*a)^2 ≤ (1-a^2)*s^2 := by
      rw [hss]
      nlinarith only [hsquared]
    by_cases hs0 : s = 0
    · have heq : c-u*a=0 := by
        rw [hs0, zero_pow (by decide : 2 ≠ 0), mul_zero] at hdiff
        nlinarith
      refine ⟨0, Real.sqrt (1-a^2), ?_, ?_⟩
      · linarith [heq]
      · rw [Real.sq_sqrt (variance_nonneg ha)]; ring
    · let y := (c-u*a)/s
      have hy : y^2 ≤ 1-a^2 := by
        unfold y
        rw [div_pow, div_le_iff₀ (sq_pos_of_ne_zero hs0)]
        exact hdiff
      refine ⟨y, Real.sqrt (1-a^2-y^2), ?_, ?_⟩
      · rw [mul_comm s y]
        have heq : y*s = c-u*a := div_mul_cancel₀ _ hs0
        rw [heq]
        ring
      · rw [Real.sq_sqrt (by linarith : 0 ≤ 1-a^2-y^2)]
        ring
  obtain ⟨y₀,z₀,h₀,h₀'⟩ := hmake a c ha hc h1
  obtain ⟨y₁,z₁,h₁,h₁'⟩ := hmake b d hb hd h2
  exact ⟨u,s,y₀,z₀,y₁,z₁,by linarith,h₀,h₁,h₀',h₁'⟩

end InfoCausalityTLM

namespace InfoCausalityTLM

open Matrix

theorem gic_landau_any_marginals (P : Behaviour) (hP : IsNSBox P) (hGIC : ParityGIC P) :
    |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
      Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2) +
      Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2) := by
  have hp (x x' y : Fin 2) : |D P x y * D P x' y| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (abs_D_le_of_box P hP x y) (abs_nonneg _) (abs_D_le_of_box P hP x' y)
  by_cases hA : ∀ x, |corrA P x| < 1
  · by_cases hB : ∀ y, |corrB P y| < 1
    · exact (eq_A26_A27 P hP ⟨hA,hB⟩).2 hGIC
    · obtain ⟨y, hy⟩ := not_forall.mp hB
      have hb : |corrB P y| = 1 := le_antisymm (corrB_abs_le P hP y) (le_of_not_gt hy)
      have hvar : 1 - corrB P y ^ 2 = 0 := by rw [← sq_abs, hb]; norm_num
      have hd := normalized_of_degenerateB P y hvar
      have hycases : y=0 ∨ y=1 := by fin_cases y <;> decide
      rcases hycases with rfl | rfl
      · simp only [hd 0, hd 1, zero_mul, sub_zero, zero_sub, abs_neg, zero_pow
          (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_mul]
        exact (hp 0 1 1).trans (le_add_of_nonneg_right (by positivity))
      · simp only [hd 0, hd 1, zero_mul, sub_zero, zero_pow
          (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one, one_mul]
        exact (hp 0 1 0).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨x, hx⟩ := not_forall.mp hA
    have ha : |corrA P x| = 1 := le_antisymm (corrA_abs_le P hP x) (le_of_not_gt hx)
    have hvar : 1 - corrA P x ^ 2 = 0 := by rw [← sq_abs, ha]; norm_num
    have hd := normalized_of_degenerateA P x hvar
    have hxcases : x=0 ∨ x=1 := by fin_cases x <;> decide
    rcases hxcases with rfl | rfl
    · simp only [hd 0, hd 1, zero_mul, sub_zero, abs_zero]
      positivity
    · simp only [hd 0, hd 1, mul_zero, sub_zero, abs_zero]
      positivity

theorem macroLocal_of_landau (P : Behaviour) (hP : IsNSBox P)
    (h : |D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1| ≤
      Real.sqrt (1 - D P 0 0 ^ 2) * Real.sqrt (1 - D P 1 0 ^ 2) +
      Real.sqrt (1 - D P 0 1 ^ 2) * Real.sqrt (1 - D P 1 1 ^ 2)) : MacroLocal P := by
  let a := D P 0 0
  let b := D P 0 1
  let c := D P 1 0
  let d := D P 1 1
  obtain ⟨u,s,y₀,z₀,y₁,z₁,hu,hc,hd,ha,hb⟩ := correlation_gram_data a b c d
    (abs_D_le_of_box P hP 0 0) (abs_D_le_of_box P hP 0 1)
    (abs_D_le_of_box P hP 1 0) (abs_D_le_of_box P hP 1 1) h
  let A₀ := corrA P 0
  let A₁ := corrA P 1
  let B₀ := corrB P 0
  let B₁ := corrB P 1
  let r₀ := Real.sqrt (1 - A₀^2)
  let r₁ := Real.sqrt (1 - A₁^2)
  let s₀ := Real.sqrt (1 - B₀^2)
  let s₁ := Real.sqrt (1 - B₁^2)
  have hr₀ : r₀^2 = 1 - A₀^2 := Real.sq_sqrt (variance_nonneg (corrA_abs_le P hP 0))
  have hr₁ : r₁^2 = 1 - A₁^2 := Real.sq_sqrt (variance_nonneg (corrA_abs_le P hP 1))
  have hs₀ : s₀^2 = 1 - B₀^2 := Real.sq_sqrt (variance_nonneg (corrB_abs_le P hP 0))
  have hs₁ : s₁^2 = 1 - B₁^2 := Real.sq_sqrt (variance_nonneg (corrB_abs_le P hP 1))
  have h₀₀ : corrAB P 0 0 - A₀*B₀ = r₀*s₀*a := covariance_factor P hP 0 0
  have h₀₁ : corrAB P 0 1 - A₀*B₁ = r₀*s₁*b := covariance_factor P hP 0 1
  have h₁₀ : corrAB P 1 0 - A₁*B₀ = r₁*s₀*c := covariance_factor P hP 1 0
  have h₁₁ : corrAB P 1 1 - A₁*B₁ = r₁*s₁*d := covariance_factor P hP 1 1
  let G : Matrix (Fin 5) (Fin 5) ℝ :=
    !![1, 0, 0, 0, 0;
       A₀, r₀, 0, 0, 0;
       A₁, r₁*u, r₁*s, 0, 0;
       B₀, s₀*a, s₀*y₀, s₀*z₀, 0;
       B₁, s₁*b, s₁*y₁, 0, s₁*z₁]
  let U := A₀*A₁ + r₀*r₁*u
  let V := B₀*B₁ + s₀*s₁*(a*b+y₀*y₁)
  have hm : momentMatrix P U V = G * Gᴴ := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals
      norm_num [momentMatrix, G, U, V, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_succ]
    all_goals
      first
      | rfl
      | linear_combination -hr₀
      | linear_combination -r₁^2 * hu - hr₁
      | linear_combination -s₀^2 * ha - hs₀
      | linear_combination -s₁^2 * hb - hs₁
      | linear_combination h₀₀
      | linear_combination h₀₁
      | linear_combination h₁₀ - r₁*s₀ * hc
      | linear_combination h₁₁ - r₁*s₁ * hd
      | ring
  exact ⟨U,V,hm.symm ▸ Matrix.posSemidef_self_mul_conjTranspose G⟩

end InfoCausalityTLM

namespace InfoCausalityTLM

theorem _root_.solution :
    (∀ P : Behaviour, IsNSBox P → ParityGIC P → MacroLocal P) ∧
    (∃ P : Behaviour, IsNSBox P ∧ MacroLocal P ∧ ¬ ParityGIC P) := by
  constructor
  · intro P hP hGIC
    exact macroLocal_of_landau P hP (gic_landau_any_marginals P hP hGIC)
  · obtain ⟨hNS, _, _, _, _, hML⟩ := eq_9_10
    obtain ⟨_, _, _, _, hIC⟩ := eq_11_12
    exact ⟨P9, hNS, hML, hIC⟩

end InfoCausalityTLM

