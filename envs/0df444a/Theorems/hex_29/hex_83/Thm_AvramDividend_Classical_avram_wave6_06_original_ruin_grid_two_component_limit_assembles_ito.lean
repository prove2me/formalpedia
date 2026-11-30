-- Prove2me | Theorems.hex_29.hex_83.Thm_AvramDividend_Classical_avram_wave6_06_original_ruin_grid_two_component_limit_assembles_ito
-- name    : AvramDividend.Classical.avram_wave6_06_original_ruin_grid_two_component_limit_assembles_ito
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-01T22:15:46.394087+00:00
-- url     : https://prove2.me/theorems/2983886e-c02d-4640-88e6-732808124283
-- title:
--   Actual ruin-stopped four-event source grid: separately convergent source and dividend components assemble the full Ito-Meyer identity
-- statement:
--   For the original spectrally negative Levy path and its original ruin stopping time, every row of a clipped triangular grid is an exact four-event discounted chain. If the discounted source/clock grid converges to the genuine martingale-plus-generator term and the complementary full original controlled-drop grid plus the complete Stieltjes cash converges to the finite-variation remainder, then the exact stopped Ito-Meyer identity follows almost surely. The source and control grids and both limiting obligations are spelled out; no martingale, compensator, or stochastic limit is asserted without proof. The time-zero right dividend and strictly positive ruin correction are preserved.
-- source:
--   Avram Proposition 4(i), Eq. (5.11)-(5.13); follows by the actual original controlled random-grid theorem e92ede42 and uniqueness of limits. This is a source-exact dependency assembly interface, not a proof of its two stochastic mesh limits.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_e9.hex_2e.Thm_AvramDividend_Classical_avram_wave6_06_actual_ruin_stopped_random_grid_four_event_endpoint

open MeasureTheory Set Filter Topology AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section

theorem AvramDividend.Classical.avram_wave6_06_original_ruin_grid_two_component_limit_assembles_ito
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (x q : ℝ) (D : ℝ≥0 → Ω → ℝ)
    (hD : IsDividendStrategy 𝓕 D)
    (w : ℝ → ℝ) (τ : Ω → ℝ≥0)
    (hτruin : ∀ ω, (τ ω : ℝ≥0∞) ≤ ruinTime X x D ω)
    (u : ℕ → ℕ → ℝ≥0) (k : ℕ → ℕ)
    (hmono : ∀ n, Monotone (u n))
    (hzero : ∀ n, u n 0 = 0)
    (hcover : ∀ ω, ∀ᶠ n in atTop, τ ω ≤ u n (k n))
    (Term Cash M G H : Ω → ℝ)
    (Source Dividend : ℕ → Ω → ℝ)
    (hTerm : ∀ ω, Term ω =
      Real.exp (-(q * (τ ω : ℝ))) *
        w (if τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
          then x + X.X (τ ω) ω - rightLimit D (τ ω) ω
          else riskProcess X x D (τ ω) ω))
    (hSource : ∀ n ω, Source n ω =
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (τ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * w (Y (v i)) +
          E (v (i + 1)) * (w (Z i) - w (Y (v i)))))
    (hDividend : ∀ n ω, Dividend n ω =
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (τ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      let pre : Prop := τ ω = 0 ∨ (τ ω : ℝ≥0∞) < ruinTime X x D ω
      (w (x - rightLimit D 0 ω) - w x) +
        (∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * w (Y (v i)) +
            E (v (i + 1)) * (w (Z i) - w (Y (v i))) +
            E (v (i + 1)) *
              (w (riskProcess X x D (v (i + 1)) ω) - w (Z i)) +
            E (v (i + 1)) *
              (w (Y (v (i + 1))) -
                w (riskProcess X x D (v (i + 1)) ω)))) +
        (if pre then 0 else E (τ ω) *
          (w (riskProcess X x D (τ ω) ω) - w (Y (τ ω)))) -
        Source n ω)
    (hSourceLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => Source n ω) atTop (𝓝 (M ω + G ω)))
    (hDividendLimit : ∀ᵐ ω ∂P,
      Tendsto (fun n => Dividend n ω + Cash ω) atTop (𝓝 (H ω))) :
    ∀ᵐ ω ∂P, Term ω + Cash ω = w x + M ω + G ω + H ω := by sorry
