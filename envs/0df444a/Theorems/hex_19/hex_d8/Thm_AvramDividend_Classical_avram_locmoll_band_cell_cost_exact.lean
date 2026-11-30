-- Prove2me | Theorems.hex_19.hex_d8.Thm_AvramDividend_Classical_avram_locmoll_band_cell_cost_exact
-- name    : AvramDividend.Classical.avram_locmoll_band_cell_cost_exact
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:42:07.906335+00:00
-- url     : https://prove2.me/theorems/19d8438c-1a23-408a-8818-af4c2a035a8d
-- title:
--   Weighted eligible cell secant equals the exact value drop, with zero for an empty cell
-- statement:
--   Weighted eligible cell secant equals the exact value drop, with zero for an empty cell
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_cell_cost_exact
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (g : ℝ → ℝ)
    (l r : ℝ≥0) (hlr : l ≤ r) (hrθ : r ≤ θ)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω) :
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let z := x + X.X r ω - rightLimit D l ω
    (μ (Ioc (l : ℝ) (r : ℝ))).toReal * (E r * Q z (B r)) =
      if l < r then E r * (g z - g (B r)) else 0 := by sorry
