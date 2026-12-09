-- Prove2me | Theorems.hex_1e.hex_0f.Thm_Noba2021_Bridges_averagedGeneratorCommutation
-- name    : Noba2021.Bridges.averagedGeneratorCommutation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:13:59.232028+00:00
-- url     : https://prove2.me/theorems/1e0fc92a-49f8-50c9-8062-a7200a1c1dd2
-- title:
--   Two-sided discounted Lévy generator commutes with integrable translation averages
-- statement:
--   Apply linearity and Fubini to the exact compensated jump kernel.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.averagedGeneratorCommutation {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) [SFinite M.ν]
    (μ : Measure ℝ) [IsFiniteMeasure μ] (q x : ℝ) (w d e : ℝ → ℝ)
    (hW : ∀ y, Integrable (fun s => w (y+s)) μ)
    (hD : Integrable (fun s => d (x+s)) μ) (hE : Integrable (fun s => e (x+s)) μ)
    (hJ : Integrable (fun p : ℝ × ℝ => jumpIntegrand w d (x+p.1) p.2) (μ.prod M.ν)) :
    let A (y : ℝ) := ∫ s, w (y+s) ∂μ
    let B (y : ℝ) := ∫ s, d (y+s) ∂μ
    let C (y : ℝ) := ∫ s, e (y+s) ∂μ
    Integrable (jumpIntegrand A B x) M.ν ∧
      generator M A B C x-q*A x =
        ∫ s, generator M w d e (x+s)-q*w (x+s) ∂μ := by sorry
