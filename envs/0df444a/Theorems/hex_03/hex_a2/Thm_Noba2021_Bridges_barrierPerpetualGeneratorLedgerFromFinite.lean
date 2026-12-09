-- Prove2me | Theorems.hex_03.hex_a2.Thm_Noba2021_Bridges_barrierPerpetualGeneratorLedgerFromFinite
-- name    : Noba2021.Bridges.barrierPerpetualGeneratorLedgerFromFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T20:56:01.964054+00:00
-- url     : https://prove2.me/theorems/03a23242-683b-5670-b2e9-e690cb771a60
-- title:
--   Finite barrier ledgers give the perpetual generator occupation identity
-- statement:
--   Take increasing horizons in both actual cash streams, use dominated occupation convergence, and send the bounded discounted terminal value to zero.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_b4.hex_d0.Thm_Noba2021_reflection_exists
import Theorems.hex_cd.hex_84.Thm_Noba2021_lemma3_3
import Theorems.hex_ec.hex_47.Thm_Noba2021_Bridges_discountedOccupiedHorizonLimit
import Theorems.hex_a0.hex_d1.Thm_Noba2021_Bridges_discountedCashFiniteToPerpetual
import Theorems.hex_55.hex_83.Thm_Noba2021_Bridges_finiteCashHorizonMeasurableOnPositiveTime
import Theorems.hex_0e.hex_fe.Thm_Noba2021_Bridges_discountedLedgerInfiniteHorizonLimit
import Theorems.hex_34.hex_48.Thm_Noba2021_lemma3_2
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.barrierPerpetualGeneratorLedgerFromFinite {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (q x β b : ℝ) (hq : 0<q) (hb : Eligible M b) (hb₀ : 0 ≤ b)
    (Y : Ω×ℝ → ℝ) (hY : Measurable Y)
    (hBY : ∀ᵐ ω ∂P, ∀ t≥0,Y (ω,t)∈Icc 0 b)
    (w g : ℝ → ℝ) (hw : Continuous w) (hg : Measurable g)
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ t∈Icc 0 b, |g t| ≤ C) :
    let π := barrier M b x
    let V (D : ℝ≥0 → Ω → ℝ) (T : ℝ) := (∫⁻ ω,
      ∫⁻ s in Icc (0:ℝ) T,ENNReal.ofReal (Real.exp (-q*s))
        ∂pathMeasure (fun u => D u ω) ∂P).toReal
    (∀ n : ℕ, Real.exp (-q*((n+1:ℕ):ℝ))*(∫ ω,w (Y (ω,((n+1:ℕ):ℝ))) ∂P)-w x+
        V π.L ((n+1:ℕ):ℝ)-β*V π.R ((n+1:ℕ):ℝ) =
      ∫ ω, ∫ s in Ioc (0:ℝ) ((n+1:ℕ):ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P) →
    v M q β b x-w x =
      ∫ ω, ∫ s in Ici (0:ℝ),Real.exp (-q*s)*g (Y (ω,s)) ∂volume ∂P := by sorry
