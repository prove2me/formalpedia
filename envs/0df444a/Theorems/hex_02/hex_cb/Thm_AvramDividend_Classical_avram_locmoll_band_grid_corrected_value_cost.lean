-- Prove2me | Theorems.hex_02.hex_cb.Thm_AvramDividend_Classical_avram_locmoll_band_grid_corrected_value_cost
-- name    : AvramDividend.Classical.avram_locmoll_band_grid_corrected_value_cost
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T07:42:04.606435+00:00
-- url     : https://prove2.me/theorems/02cbc08a-4704-452d-ac42-2830a8575403
-- title:
--   Total corrected physical cell cost equals the raw grid value drops less the single terminal correction
-- statement:
--   Total corrected physical cell cost equals the raw grid value drops less the single terminal correction
-- source:
--   Exact physical dividend grid ledger b1fb1ecb-b85a-5b16-a96e-a6d7836b45a4

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_grid_corrected_value_cost
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (x q : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (θ : ℝ≥0) (g : ℝ → ℝ)
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ) :
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let B : ℝ≥0 → ℝ := fun r =>
      if r = θ ∧ ¬ (r = 0 ∨ (r : ℝ≥0∞) < ruinTime X x D ω)
      then riskProcess X x D r ω else x + X.X r ω - rightLimit D r ω
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q * (r : ℝ)))
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    (∑ i ∈ Finset.range N, if v i < v (i+1) then E (v (i+1)) * (g (Z i) - g (B (v (i+1)))) else 0) =
      (∑ i ∈ Finset.range N, E (v (i+1)) * (g (Z i) - g (Y (v (i+1))))) -
        (if θ = 0 ∨ (θ : ℝ≥0∞) < ruinTime X x D ω then 0 else
          E θ * (g (riskProcess X x D θ ω) - g (Y θ))) := by sorry
