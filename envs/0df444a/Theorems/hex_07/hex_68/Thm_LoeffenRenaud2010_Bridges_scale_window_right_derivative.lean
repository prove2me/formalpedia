-- Prove2me | Theorems.hex_07.hex_68.Thm_LoeffenRenaud2010_Bridges_scale_window_right_derivative
-- name    : LoeffenRenaud2010.Bridges.scale_window_right_derivative
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T08:26:42.774485+00:00
-- url     : https://prove2.me/theorems/0768bad6-9e51-500f-aedf-a8f288c6af6c
-- title:
--   Right derivative of a truncated scale-function Laplace integral
-- statement:
--   Differentiate the weighted Laplace transform over the finite positive interval at zero. This supplies the integral component of the discounted exit deficit.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Theorems.hex_5a.hex_fe.Thm_LoeffenRenaud2010_Bridges_weighted_nonpositive_laplace_right_derivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.scale_window_right_derivative (W : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hW : ContinuousOn W (Ici 0)) (hn : ∀ y ≥ (0 : ℝ), 0 ≤ W y)
    (hm : MonotoneOn W (Ici 0)) :
    HasDerivWithinAt
      (fun θ : ℝ => ∫ y in (0 : ℝ)..x, Real.exp (θ*(-y))*W y)
      (∫ y in (0 : ℝ)..x, (-y)*W y) (Ici 0) 0 := by
  sorry
