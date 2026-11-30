-- Prove2me | solution 1 for NullConeCap.spectral_boost_response
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:57:52.398864+00:00
-- url     : https://prove2.me/submissions/26f372d1-b938-44db-9a52-394019c7a5c5

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Theorems.hex_ba.hex_df.Thm_NullConeCap_spectral_boost_distance

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

theorem solution {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μ : Measure X} (T : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (s : X → ℝ)
    (η s₀ B : ℝ) (O : H →L[ℂ] H) (v w : H)
    (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (phase : ∀ᵐ x ∂μ, T w x = (Complex.exp (Complex.I * (((η / (2 * Real.pi)) * (s x - s₀) : ℝ) : ℂ))) * T v x)
    (moment : Integrable (fun x => (s x - s₀) ^ 2 * ‖T v x‖ ^ 2) μ)
    (spread : (∫ x, (s x - s₀) ^ 2 * ‖T v x‖ ^ 2 ∂μ) ≤ B) :
    |(inner ℂ w (O w)).re - (inner ℂ v (O v)).re| ≤
      |η| * ‖O‖ / Real.pi * Real.sqrt B := by
  let α := η / (2 * Real.pi)
  have hB : 0 ≤ B := (integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans spread
  have move : ‖w - v‖ ≤ |α| * Real.sqrt B := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt hB]
    exact (NullConeCap.spectral_boost_distance T s α s₀ v w phase moment).trans
      (mul_le_mul_of_nonneg_left spread (sq_nonneg _))
  calc
    _ ≤ ‖inner ℂ w (O w) - inner ℂ v (O v)‖ := Complex.abs_re_le_norm _
    _ = ‖inner ℂ (w - v) (O w) + inner ℂ v (O (w - v))‖ := by
      rw [inner_sub_left, O.map_sub, inner_sub_right, sub_add_sub_cancel]
    _ ≤ ‖inner ℂ (w - v) (O w)‖ + ‖inner ℂ v (O (w - v))‖ := norm_add_le _ _
    _ ≤ ‖w - v‖ * ‖O w‖ + ‖v‖ * ‖O (w - v)‖ :=
      add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ ≤ ‖w - v‖ * (‖O‖ * ‖w‖) + ‖v‖ * (‖O‖ * ‖w - v‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (O.le_opNorm _) (norm_nonneg _))
    _ = 2 * ‖O‖ * ‖w - v‖ := by rw [hw, hv]; ring
    _ ≤ 2 * ‖O‖ * (|α| * Real.sqrt B) := mul_le_mul_of_nonneg_left move (by positivity)
    _ = _ := by
      rw [show |α| = |η| / (2 * Real.pi) by
        change |η / (2 * Real.pi)| = _
        rw [abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]]
      field_simp <;> ring
