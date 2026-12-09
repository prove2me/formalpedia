-- Prove2me | Theorems.hex_18.hex_e5.Thm_Noba2021_Bridges_killedScaleKernelSubtraction
-- name    : Noba2021.Bridges.killedScaleKernelSubtraction
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:47:15.197692+00:00
-- url     : https://prove2.me/theorems/18e59868-0551-5c38-bdb6-d8885a3497fb
-- title:
--   Finite-interval killed scale kernel by half-line subtraction
-- statement:
--   At exact upper landing, the discounted exit factor W(x)/W(a) cancels the shared half-line exponential term, leaving the finite-interval scale kernel.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.killedScaleKernelSubtraction (W J : ℝ → ℝ) (x a φ : ℝ) (hW : W a ≠ 0)
    (μ : Measure ℝ)
    (hX : Integrable (fun y => (Real.exp (-φ*y)*W x-W (x-y))*J y) μ)
    (hA : Integrable (fun y => (Real.exp (-φ*y)*W a-W (a-y))*J y) μ)
    (K : ℝ)
    (hK : (∫ y, (Real.exp (-φ*y)*W x-W (x-y))*J y ∂μ) =
      K+W x/W a*(∫ y, (Real.exp (-φ*y)*W a-W (a-y))*J y ∂μ)) :
    K=(∫ y, (W x/W a*W (a-y)-W (x-y))*J y ∂μ) := by sorry
