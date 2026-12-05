-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.half_stable_difference_laplace_and_nonmonotone
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:31.52567+00:00
-- url     : https://prove2.me/submissions/db0a49b6-96b1-4ff2-93bb-a3a27623542f

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Analysis.SpecialFunctions.Sqrt

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- The difference of unit time and a half-stable subordinator has
Laplace exponent θ minus sqrt(2θ), and does not have nonincreasing paths. -/
theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : ℝ≥0 → Ω → ℝ)
    (hS : IsHalfStableSubordinator P S) (hM : ∀ t, Measurable (S t)) :
    let X (t : ℝ≥0) (w : Ω) := (t : ℝ) - S t w
    (∀ (β : ℝ) (t : ℝ≥0), 0 ≤ β →
      Integrable (fun w => Real.exp (β * X t w)) P ∧
      (∫ w, Real.exp (β * X t w) ∂P) =
        Real.exp ((t : ℝ) * (β - Real.sqrt (2 * β)))) ∧
      ¬ (∀ᵐ w ∂P, Antitone (fun t => X t w)) := by
  intro X
  have hPos (t : ℝ≥0) : ∀ᵐ w ∂P, 0 ≤ S t w :=
    hS.2.1.mono fun w h => h.1 ▸ h.2 (show (0 : ℝ≥0) ≤ t from bot_le)
  have hLap (β : ℝ) (t : ℝ≥0) (hβ : 0 ≤ β) :
      Integrable (fun w => Real.exp (β * X t w)) P ∧
      (∫ w, Real.exp (β * X t w) ∂P) =
        Real.exp ((t : ℝ) * (β - Real.sqrt (2 * β))) := by
    have hm : Measurable (fun w => Real.exp (β * X t w)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_const.sub (hM t)))
    refine ⟨?_, ?_⟩
    · apply Integrable.of_bound hm.aestronglyMeasurable (Real.exp (β * (t : ℝ)))
      filter_upwards [hPos t] with w hw
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_self _ hw) hβ)
    · have hEq (w : Ω) : Real.exp (β * X t w) =
          Real.exp (β * (t : ℝ)) * Real.exp (-β * S t w) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [X]
        ring
      simp_rw [hEq, integral_const_mul, hS.2.2 t β hβ]
      rw [← Real.exp_add]
      congr 1
      ring
  refine ⟨hLap, ?_⟩
  intro h
  have hi := hLap 8 1 (by norm_num)
  have he : (∫ w, Real.exp (8 * X 1 w) ∂P) ≤ 1 := by
    have hh : Real.exp ∘ (fun w => 8 * X 1 w) ≤ᵐ[P] (fun _ => (1 : ℝ)) := by
      filter_upwards [h] with w hw
      have h0 : X 0 w = 0 := by simp [X, hS.1.start_zero]
      have hx : X 1 w ≤ 0 := h0 ▸ hw zero_le_one
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hx)
    have hm := integral_mono_ae hi.1 (integrable_const (1 : ℝ)) hh
    simpa using hm
  rw [hi.2] at he
  have he' := Real.exp_le_one_iff.mp he
  have hsq : Real.sqrt (2 * 8 : ℝ) = 4 := by norm_num
  rw [hsq] at he'
  norm_num at he'
