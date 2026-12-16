-- Prove2me | solution 1 for Chemotaxis.Paper1.capWeighted_fourTerm_l2_bounded
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:27:02.569349+00:00
-- url     : https://prove2.me/submissions/61ab5f7e-78da-4cea-ad21-966b7fec463d

import Definitions.hex_31.hex_30.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityCap
import Mathlib

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeight_continuous (eta R : ℝ) :
    Continuous (capWeight eta R) := by
  unfold capWeight
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  · intro z
    positivity
end Chemotaxis.Paper1
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper1
theorem capWeightSqrt_continuous (eta R : ℝ) :
    Continuous (capWeightSqrt eta R) := by
  unfold capWeightSqrt
  exact (capWeight_continuous eta R).sqrt
end Chemotaxis.Paper1
end
end

open Chemotaxis.Paper1
open Filter MeasureTheory Set
open Chemotaxis

theorem solution
    {eta R C1 C2 C3 C4 : ℝ}
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) (hC4 : 0 ≤ C4)
    {out q1 q2 q3 q4 : ℝ → ℝ}
    (hout : Continuous out)
    (hq1 : Integrable (fun x => capWeight eta R x * |q1 x| ^ 2))
    (hq2 : Integrable (fun x => capWeight eta R x * |q2 x| ^ 2))
    (hq3 : Integrable (fun x => capWeight eta R x * |q3 x| ^ 2))
    (hq4 : Integrable (fun x => capWeight eta R x * |q4 x| ^ 2))
    (hpoint : ∀ x, |out x| ≤
      C1 * |q1 x| + C2 * |q2 x| + C3 * |q3 x| + C4 * |q4 x|) :
    Integrable (fun x => (capWeightSqrt eta R x * out x) ^ 2) ∧
      (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) ≤
        4 * (C1 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q1 x| ^ 2) +
          C2 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q2 x| ^ 2) +
          C3 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q3 x| ^ 2) +
          C4 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q4 x| ^ 2)) := by
  let Q1 : ℝ → ℝ := fun x => capWeightSqrt eta R x * q1 x
  let Q2 : ℝ → ℝ := fun x => capWeightSqrt eta R x * q2 x
  let Q3 : ℝ → ℝ := fun x => capWeightSqrt eta R x * q3 x
  let Q4 : ℝ → ℝ := fun x => capWeightSqrt eta R x * q4 x
  let O : ℝ → ℝ := fun x => capWeightSqrt eta R x * out x
  have hQi (q : ℝ → ℝ)
      (hq : Integrable (fun x => capWeight eta R x * |q x| ^ 2)) :
      Integrable (fun x => (capWeightSqrt eta R x * q x) ^ 2) := by
    refine hq.congr (Eventually.of_forall fun x => ?_)
    exact (capWeightSqrt_mul_sq_eq eta R x (q x)).symm
  have hQ1 := hQi q1 hq1
  have hQ2 := hQi q2 hq2
  have hQ3 := hQi q3 hq3
  have hQ4 := hQi q4 hq4
  have hT1 : Integrable (fun x => C1 ^ 2 * Q1 x ^ 2) := by
    simpa only [Q1] using hQ1.const_mul (C1 ^ 2)
  have hT2 : Integrable (fun x => C2 ^ 2 * Q2 x ^ 2) := by
    simpa only [Q2] using hQ2.const_mul (C2 ^ 2)
  have hT3 : Integrable (fun x => C3 ^ 2 * Q3 x ^ 2) := by
    simpa only [Q3] using hQ3.const_mul (C3 ^ 2)
  have hT4 : Integrable (fun x => C4 ^ 2 * Q4 x ^ 2) := by
    simpa only [Q4] using hQ4.const_mul (C4 ^ 2)
  have hpointW : ∀ x, |O x| ≤
      C1 * |Q1 x| + C2 * |Q2 x| + C3 * |Q3 x| + C4 * |Q4 x| := by
    intro x
    have hw : 0 ≤ capWeightSqrt eta R x := (capWeightSqrt_pos eta R x).le
    dsimp [O, Q1, Q2, Q3, Q4]
    rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg hw]
    calc
      capWeightSqrt eta R x * |out x| ≤ capWeightSqrt eta R x *
          (C1 * |q1 x| + C2 * |q2 x| + C3 * |q3 x| + C4 * |q4 x|) :=
        mul_le_mul_of_nonneg_left (hpoint x) hw
      _ = C1 * (capWeightSqrt eta R x * |q1 x|) +
          C2 * (capWeightSqrt eta R x * |q2 x|) +
          C3 * (capWeightSqrt eta R x * |q3 x|) +
          C4 * (capWeightSqrt eta R x * |q4 x|) := by ring
  have hpointSq : ∀ x, O x ^ 2 ≤ 4 *
      (C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
        C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2) := by
    intro x
    let a := C1 * |Q1 x|
    let b := C2 * |Q2 x|
    let c := C3 * |Q3 x|
    let d := C4 * |Q4 x|
    have ha : 0 ≤ a := mul_nonneg hC1 (abs_nonneg _)
    have hb : 0 ≤ b := mul_nonneg hC2 (abs_nonneg _)
    have hc : 0 ≤ c := mul_nonneg hC3 (abs_nonneg _)
    have hd : 0 ≤ d := mul_nonneg hC4 (abs_nonneg _)
    have hs := (sq_le_sq₀ (abs_nonneg _)
      (add_nonneg (add_nonneg (add_nonneg ha hb) hc) hd)).2 (hpointW x)
    have hsum : (a + b + c + d) ^ 2 ≤
        4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    calc
      O x ^ 2 = |O x| ^ 2 := (sq_abs _).symm
      _ ≤ (a + b + c + d) ^ 2 := hs
      _ ≤ 4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) := hsum
      _ = 4 * (C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
          C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2) := by
        dsimp [a, b, c, d]
        rw [mul_pow, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs, sq_abs]
  have hmajor : Integrable (fun x => 4 *
      (C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
        C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2)) := by
    exact (((hT1.add hT2).add hT3).add hT4).const_mul 4
  have hOcont : Continuous O :=
    (capWeightSqrt_continuous eta R).mul hout
  have hO : Integrable (fun x => O x ^ 2) := by
    refine Integrable.mono' hmajor (hOcont.pow 2).aestronglyMeasurable ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpointSq x
  refine ⟨by simpa only [O] using hO, ?_⟩
  calc
    (∫ x : ℝ, (capWeightSqrt eta R x * out x) ^ 2) =
        ∫ x : ℝ, O x ^ 2 := by rfl
    _ ≤ ∫ x : ℝ, 4 *
        (C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
          C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2) :=
      integral_mono hO hmajor hpointSq
    _ = 4 * (C1 ^ 2 * (∫ x : ℝ, Q1 x ^ 2) +
        C2 ^ 2 * (∫ x : ℝ, Q2 x ^ 2) +
        C3 ^ 2 * (∫ x : ℝ, Q3 x ^ 2) +
        C4 ^ 2 * (∫ x : ℝ, Q4 x ^ 2)) := by
      have hsumint :
          (∫ x : ℝ, C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
              C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2) =
            C1 ^ 2 * (∫ x : ℝ, Q1 x ^ 2) +
              C2 ^ 2 * (∫ x : ℝ, Q2 x ^ 2) +
              C3 ^ 2 * (∫ x : ℝ, Q3 x ^ 2) +
              C4 ^ 2 * (∫ x : ℝ, Q4 x ^ 2) := by
        calc
          (∫ x : ℝ, C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
              C3 ^ 2 * Q3 x ^ 2 + C4 ^ 2 * Q4 x ^ 2) =
              (∫ x : ℝ, C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2 +
                C3 ^ 2 * Q3 x ^ 2) +
              ∫ x : ℝ, C4 ^ 2 * Q4 x ^ 2 :=
            integral_add ((hT1.add hT2).add hT3) hT4
          _ = ((∫ x : ℝ, C1 ^ 2 * Q1 x ^ 2 + C2 ^ 2 * Q2 x ^ 2) +
                ∫ x : ℝ, C3 ^ 2 * Q3 x ^ 2) +
              ∫ x : ℝ, C4 ^ 2 * Q4 x ^ 2 := by
            exact congrArg (fun z => z + ∫ x : ℝ, C4 ^ 2 * Q4 x ^ 2)
              (integral_add (hT1.add hT2) hT3)
          _ = (((∫ x : ℝ, C1 ^ 2 * Q1 x ^ 2) +
                ∫ x : ℝ, C2 ^ 2 * Q2 x ^ 2) +
                ∫ x : ℝ, C3 ^ 2 * Q3 x ^ 2) +
              ∫ x : ℝ, C4 ^ 2 * Q4 x ^ 2 := by
            exact congrArg
              (fun z => (z + ∫ x : ℝ, C3 ^ 2 * Q3 x ^ 2) +
                ∫ x : ℝ, C4 ^ 2 * Q4 x ^ 2)
              (integral_add hT1 hT2)
          _ = _ := by simp only [integral_const_mul]
      rw [integral_const_mul, hsumint]
    _ = 4 * (C1 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q1 x| ^ 2) +
        C2 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q2 x| ^ 2) +
        C3 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q3 x| ^ 2) +
        C4 ^ 2 * (∫ x : ℝ, capWeight eta R x * |q4 x| ^ 2)) := by
      have hQ1eq : (∫ x : ℝ, Q1 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |q1 x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x _
      have hQ2eq : (∫ x : ℝ, Q2 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |q2 x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x _
      have hQ3eq : (∫ x : ℝ, Q3 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |q3 x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x _
      have hQ4eq : (∫ x : ℝ, Q4 x ^ 2) =
          ∫ x : ℝ, capWeight eta R x * |q4 x| ^ 2 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x =>
          capWeightSqrt_mul_sq_eq eta R x _
      rw [hQ1eq, hQ2eq, hQ3eq, hQ4eq]
