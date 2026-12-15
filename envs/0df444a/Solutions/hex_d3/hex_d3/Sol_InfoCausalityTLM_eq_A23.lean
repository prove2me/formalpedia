-- Prove2me | solution 1 for InfoCausalityTLM.eq_A23
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T22:47:06.404035+00:00
-- url     : https://prove2.me/submissions/b36d0420-0790-445c-ac62-47a19df95935

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol
import Theorems.hex_b5.hex_0c.Thm_InfoCausalityTLM_eq_A11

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

open Filter
open scoped Topology

@[simp] theorem bit_add_one_one : (1 : Fin 2) + 1 = 0 := by decide

@[simp] theorem bit_sign_zero : sgn (0 : Fin 2) = 1 := by norm_num [sgn]
@[simp] theorem bit_sign_one : sgn (1 : Fin 2) = -1 := by norm_num [sgn]
@[simp] theorem bit_sign_sq (b : Fin 2) : sgn b ^ 2 = 1 := by
  fin_cases b <;> norm_num [sgn]

theorem input_nonneg {ε : ℝ} (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (x0 x1 : Fin 2) :
    0 ≤ inputLaw ε x0 x1 := by
  fin_cases x0 <;> fin_cases x1 <;> norm_num [inputLaw, sgn] <;> linarith

theorem input_sum_row (ε : ℝ) (x0 : Fin 2) : ∑ x1, inputLaw ε x0 x1 = 1 / 2 := by
  fin_cases x0 <;> norm_num [Fin.sum_univ_two, inputLaw, sgn] <;> ring

theorem input_sum_all (ε : ℝ) : ∑ x0, ∑ x1, inputLaw ε x0 x1 = 1 := by
  simp only [input_sum_row]
  norm_num [Fin.sum_univ_two]

theorem channelA6_eventually (f : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    ∀ᶠ e : ℝ in 𝓝 0, IsBinaryChannel (channelA6 e f) := by
  have he : ∀ x0 x1 a m, ∀ᶠ e : ℝ in 𝓝 0, 0 ≤ channelA6 e f x0 x1 a m := by
    intro x0 x1 a m
    have hc : ContinuousAt (fun e : ℝ => channelA6 e f x0 x1 a m) 0 := by
      unfold channelA6
      fun_prop
    apply (hc.eventually (Ioi_mem_nhds (a := (0 : ℝ)) ?_)).mono
    · exact fun _ h => le_of_lt h
    · simp [channelA6]
  have h := (Filter.eventually_all.mpr fun x0 =>
    Filter.eventually_all.mpr fun x1 => Filter.eventually_all.mpr fun a =>
      Filter.eventually_all.mpr fun m => he x0 x1 a m)
  filter_upwards [h] with e hp
  refine ⟨hp, ?_⟩
  intro x0 x1 a
  norm_num [channelA6, Fin.sum_univ_two, sgn]
  <;> ring

theorem centeredA_mean (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x * (sgn a - corrA P x) = 0 := by
  have hs := margA_sum P hP x
  norm_num [Fin.sum_univ_two, corrA, sgn] at hs ⊢
  linear_combination -(margA P 0 x - margA P 1 x) * hs

theorem centeredA_second (P : Behaviour) (hP : IsNSBox P) (x : Fin 2) :
    ∑ a, margA P a x * (sgn a - corrA P x)^2 = 1 - corrA P x^2 := by
  have hs := margA_sum P hP x
  norm_num [Fin.sum_univ_two, corrA, sgn] at hs ⊢
  linear_combination ((margA P 0 x - margA P 1 x)^2 + 1) * hs

theorem centeredA_withB (P : Behaviour) (hP : IsNSBox P) (x y b : Fin 2) :
    ∑ a, (sgn a - corrA P x) * P a b x y =
      sgn b * (corrAB P x y - corrA P x * corrB P y) / 2 := by
  rw [corrAB_entries, corrB_entries P hP x y, corrA_entries P hP x y]
  have h := hP.normalized x y
  simp only [Fin.sum_univ_two] at h ⊢
  fin_cases b <;> norm_num [sgn] <;>
    first
    | linear_combination (-(P 0 0 x y + P 0 1 x y - (P 1 0 x y + P 1 1 x y)) / 2) * h
    | linear_combination ((P 0 0 x y + P 0 1 x y - (P 1 0 x y + P 1 1 x y)) / 2) * h

noncomputable def bobFactor (P : Behaviour) (b y : Fin 2) : ℝ :=
  sgn b * Real.sqrt (1 - corrB P y^2) / 2

theorem bobFactor_second (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (y : Fin 2) : ∑ b, (bobFactor P b y)^2 / margB P b y = 1 := by
  have h0 := margB_pos P hP hnd.2 0 y
  have h1 := margB_pos P hP hnd.2 1 y
  have hs := margB_sum P hP y
  rw [Fin.sum_univ_two] at hs
  have hr := Real.sq_sqrt (variance_pos (hnd.2 y)).le
  have hvar : 1 - corrB P y^2 = 4 * (margB P 0 y * margB P 1 y) := by
    simp only [corrB, Fin.sum_univ_two, bit_sign_zero, bit_sign_one]
    linear_combination -(margB P 0 y + margB P 1 y + 1) * hs
  have hout : Real.sqrt (1 - corrB P y^2)^2 = 4 * (margB P 0 y * margB P 1 y) :=
    hr.trans hvar
  rw [Fin.sum_univ_two]
  unfold bobFactor
  simp only [bit_sign_zero, bit_sign_one, one_mul, neg_one_mul, div_pow, neg_sq, hout]
  calc
    4 * (margB P 0 y * margB P 1 y) / 2 ^ 2 / margB P 0 y +
      4 * (margB P 0 y * margB P 1 y) / 2 ^ 2 / margB P 1 y =
        margB P 1 y + margB P 0 y := by field_simp; ring
    _ = 1 := by linarith

end InfoCausalityTLM

namespace InfoCausalityTLM
open Filter
open scoped Topology

theorem _root_.solution (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (hGIC : ParityGIC P) (ε : ℝ) (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (κ₀ κ₁ : ℝ) :
    κ₀ ^ 2 * (D P 0 0 ^ 2 * ((1 + ε) / 2) ^ 2 + D P 0 1 ^ 2 * ((1 - ε ^ 2) / 4) - (1 + ε) / 2)
      + κ₁ ^ 2 * (D P 1 0 ^ 2 * ((1 - ε) / 2) ^ 2 + D P 1 1 ^ 2 * ((1 - ε ^ 2) / 4)
          - (1 - ε) / 2)
      + 2 * κ₀ * κ₁ * ((1 - ε ^ 2) / 4) * (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ≤ 0 := by
  let k : Fin 2 → ℝ := fun x => if x = 0 then κ₀ else κ₁
  let A (x : Fin 2) := corrA P x
  let B (y : Fin 2) := corrB P y
  let R (x : Fin 2) := Real.sqrt (1 - A x ^ 2)
  let f : Fin 2 → Fin 2 → Fin 2 → ℝ := fun x0 x1 a =>
    (sgn x0 * k (x0+x1) / R (x0+x1)) * (sgn a - A (x0+x1))
  -- Center Alice's sign at her marginal mean in the perturbation (A20).
  -- This cancels the Alice-only term before taking the finite sums in (A11).
  have hIC : ∀ᶠ e in 𝓝[>] (0 : ℝ), gicLHS P ε (channelA6 e f) ≤ gicRHS P ε (channelA6 e f) :=
    ((channelA6_eventually f).filter_mono nhdsWithin_le_nhds).mono fun e he =>
      hGIC ε hε0 hε1 _ he
  have h := eq_A11 P hP hnd.2 ε hε0 hε1 f hIC
  dsimp only at h
  let χ (x0 x1 y b : Fin 2) := ∑ a, f x0 x1 a * P a b (x0+x1) y
  let g (b y : Fin 2) := bobFactor P b y
  let w (x : Fin 2) := (1 + sgn x * ε)/2
  let z (x y : Fin 2) := k x * D P x y
  let W (y : Fin 2) := w 0 * z 0 y + w 1 * z 1 y
  have hR (x : Fin 2) : 0 < R x := Real.sqrt_pos.mpr (variance_pos (hnd.1 x))
  have hRsq (x : Fin 2) : (R x)^2 = 1 - A x^2 := Real.sq_sqrt (variance_pos (hnd.1 x)).le
  have hc (x y : Fin 2) : corrAB P x y - A x * B y =
      D P x y * (R x * Real.sqrt (1 - B y^2)) := by
    have hnr : R x * Real.sqrt (1-B y^2) ≠ 0 :=
      mul_ne_zero (hR x).ne' (Real.sqrt_pos.mpr (variance_pos (hnd.2 y))).ne'
    unfold D
    rw [Real.sqrt_mul (variance_pos (hnd.1 x)).le]
    exact (div_mul_cancel₀ _ hnr).symm
  have hχ (x0 x1 y b : Fin 2) : χ x0 x1 y b = sgn x0 * g b y * z (x0+x1) y := by
    unfold χ f
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [centeredA_withB P hP, hc]
    dsimp [g, bobFactor, z, B]
    field_simp [(hR (x0+x1)).ne']
    <;> ring
  have hw (x0 x1 : Fin 2) : inputLaw ε x0 x1 = w (x0+x1) / 2 := by
    unfold inputLaw w
    ring
  have hcond (x0 x1 : Fin 2) :
      inputLaw ε x0 x1 / (∑ x1', inputLaw ε x0 x1') = w (x0+x1) := by
    rw [input_sum_row, hw]
    ring
  have hzero (b : Fin 2) : (∑ x0, ∑ x1, χ x0 x1 0 b * inputLaw ε x0 x1) = 0 := by
    simp only [Fin.sum_univ_two, hχ, hw, zero_add, add_zero, bit_add_one_one,
      bit_sign_zero, bit_sign_one, one_mul, neg_one_mul]
    ring
  have hcomb (x0 y b : Fin 2) :
      (∑ x1, χ x0 x1 y b * (inputLaw ε x0 x1 / ∑ x1', inputLaw ε x0 x1')) =
        sgn x0 * g b y * W y := by
    simp only [hcond,hχ]
    have hx0 : x0 = 0 ∨ x0 = 1 := by fin_cases x0 <;> decide
    rcases hx0 with rfl | rfl <;>
      simp only [Fin.sum_univ_two,zero_add,add_zero,bit_add_one_one,W] <;> ring
  have hsumg (y : Fin 2) (q : ℝ) :
      (∑ b, (g b y*q)^2 / margB P b y) = q^2 := by
    have heq (b : Fin 2) :
        (g b y*q)^2 / margB P b y = (g b y)^2 / margB P b y * q^2 := by ring
    simp only [heq, ← Finset.sum_mul, g, bobFactor_second P hP hnd, one_mul]
  have hblend (x0 y : Fin 2) :
      (∑ b, (sgn x0 * g b y * W y)^2 / margB P b y) = (W y)^2 := by
    simp only [mul_pow, bit_sign_sq, one_mul]
    have hh := hsumg y (W y)
    simpa only [mul_pow] using hh
  have ht1 : (1/2 * ∑ x0, ∑ b, ∑ y,
      sgn y * (∑ x1, χ x0 x1 y b * (inputLaw ε x0 x1 / ∑ x1', inputLaw ε x0 x1'))^2 /
        margB P b y) = W 0 ^ 2 - W 1 ^ 2 := by
    simp only [hcomb]
    have hb (x0 : Fin 2) : (∑ b, ∑ y, sgn y *
        (sgn x0 * g b y * W y)^2 / margB P b y) = W 0 ^ 2 - W 1 ^ 2 := by
      rw [Finset.sum_comm, Fin.sum_univ_two]
      simp only [bit_sign_zero, bit_sign_one, one_mul, neg_one_mul, neg_div,
        Finset.sum_neg_distrib, hblend, sub_eq_add_neg]
    simp only [hb]
    rw [Fin.sum_univ_two]
    ring
  have ht2 : (∑ x0, ∑ x1, inputLaw ε x0 x1 * ∑ b, χ x0 x1 1 b^2 / margB P b 1) =
      w 0 * z 0 1 ^ 2 + w 1 * z 1 1 ^ 2 := by
    have hrow (x0 x1 : Fin 2) :
        (∑ b, χ x0 x1 1 b^2 / margB P b 1) = z (x0+x1) 1 ^ 2 := by
      simp only [hχ, mul_pow, bit_sign_sq, one_mul]
      simpa only [mul_pow] using hsumg 1 (z (x0+x1) 1)
    simp only [hrow, hw, Fin.sum_univ_two, add_zero, zero_add, bit_add_one_one]
    ring
  have hmean (x0 x1 : Fin 2) :
      (∑ a, f x0 x1 a * margA P a (x0+x1) * inputLaw ε x0 x1) = 0 := by
    rw [← Finset.sum_mul]
    simp only [f, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ a, (sgn a - A (x0+x1)) * margA P a (x0+x1)) =
        ∑ a, margA P a (x0+x1) * (sgn a - A (x0+x1)) by simp only [mul_comm],
      centeredA_mean P hP]
    simp
  have hvar (x0 x1 : Fin 2) :
      (∑ a, margA P a (x0+x1) * inputLaw ε x0 x1 * f x0 x1 a ^ 2) =
        inputLaw ε x0 x1 * k (x0+x1)^2 := by
    let x := x0+x1
    let q := inputLaw ε x0 x1
    calc
      (∑ a, margA P a x * q * f x0 x1 a ^ 2) =
          (q * (sgn x0 * k x / R x)^2) *
            ∑ a, margA P a x * (sgn a-A x)^2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        simp only [f, x, mul_pow]
        ring
      _ = q * k x ^ 2 := by
        rw [centeredA_second P hP, ← hRsq]
        field_simp [(hR x).ne']
        simp only [bit_sign_sq, one_mul, mul_one]
  have ht3 : (∑ x0, ∑ x1, ∑ a, margA P a (x0+x1) * inputLaw ε x0 x1 * f x0 x1 a ^ 2) =
      w 0 * κ₀ ^ 2 + w 1 * κ₁ ^ 2 := by
    simp only [hvar]
    have hk0 : k 0 = κ₀ := by simp [k]
    have hk1 : k 1 = κ₁ := by exact if_neg (by decide : (1 : Fin 2) ≠ 0)
    simp only [hw,Fin.sum_univ_two, add_zero, zero_add, bit_add_one_one, hk0, hk1]
    ring
  change -(∑ b, (∑ x0, ∑ x1, χ x0 x1 0 b * inputLaw ε x0 x1)^2 / margB P b 0) +
    (1/2 * ∑ x0, ∑ b, ∑ y, sgn y *
      (∑ x1, χ x0 x1 y b * (inputLaw ε x0 x1 / ∑ x1', inputLaw ε x0 x1'))^2 /
        margB P b y) +
    (∑ x0, ∑ x1, inputLaw ε x0 x1 * ∑ b, χ x0 x1 1 b^2 / margB P b 1) ≤
    -(∑ x0, ∑ x1, ∑ a, f x0 x1 a * margA P a (x0+x1) * inputLaw ε x0 x1)^2 +
    ∑ x0, ∑ x1, ∑ a, margA P a (x0+x1) * inputLaw ε x0 x1 * f x0 x1 a ^ 2 at h
  simp only [hzero, ht1, ht2, hmean, ht3, zero_pow (by decide : 2 ≠ 0), zero_div,
    Finset.sum_const_zero, neg_zero, zero_add] at h
  have hk0 : k 0 = κ₀ := by simp [k]
  have hk1 : k 1 = κ₁ := by exact if_neg (by decide : (1 : Fin 2) ≠ 0)
  simp only [W, z, w, bit_sign_zero, bit_sign_one, one_mul, neg_one_mul, hk0, hk1] at h
  nlinarith only [h]

end InfoCausalityTLM

