-- Prove2me | Theorems.hex_40.hex_b7.Thm_AvramDividend_Classical_avram_locmoll_band_source_row_bound
-- name    : AvramDividend.Classical.avram_locmoll_band_source_row_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T10:18:48.948974+00:00
-- url     : https://prove2.me/theorems/40b7fa62-d558-4274-9340-fc3783598abe
-- title:
--   Bounded Lipschitz test has uniform physical source row bound by eligible dividend mass
-- statement:
--   Exact clipped source row is bounded by twice the test bound plus Lipschitz constant times eligible dividend mass.
-- source:
--   3b998e23-2ac6-4464-8fbc-b10c776ba4d7

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem AvramDividend.Classical.avram_locmoll_band_source_row_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (hq : 0 ≤ q) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D) (ω : Ω) (θ : ℝ≥0)
    (hθ : (θ : ℝ≥0∞) ≤ ruinTime X x D ω)
    (f : ℝ → ℝ) (M K : ℝ) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hf : ∀ y, |f y| ≤ M) (hLip : ∀ a b, b ≤ a → |f a-f b| ≤ K*(a-b))
    (v : ℕ → ℝ≥0) (N : ℕ) (hv : Monotone v) (h0 : v 0 = 0) (hN : v N = θ)
    (hc : ∀ t ∈ Ioc (0 : ℝ) (θ : ℝ), ∃ i ∈ Finset.range N,
      t ∈ Ioc (v i : ℝ) (v (i+1) : ℝ) ∧
      ∀ j ∈ Finset.range N, t ∈ Ioc (v j : ℝ) (v (j+1) : ℝ) → j = i) :
    let μ := (dividendMeasure D ω).restrict (paymentTimes (ruinTime X x D ω) ∩ Iic (θ : ℝ))
    let E : ℝ≥0 → ℝ := fun r => Real.exp (-(q*(r : ℝ)))
    let Y : ℝ≥0 → ℝ := fun r => x + X.X r ω - rightLimit D r ω
    let Z : ℕ → ℝ := fun i => x + X.X (v (i+1)) ω - rightLimit D (v i) ω
    let Source := ∑ i ∈ Finset.range N,
      ((E (v (i+1)) - E (v i))*f (Y (v i)) + E (v (i+1))*(f (Z i)-f (Y (v i))))
    ‖Source‖ ≤ 2*M+K*(μ Set.univ).toReal := by sorry
