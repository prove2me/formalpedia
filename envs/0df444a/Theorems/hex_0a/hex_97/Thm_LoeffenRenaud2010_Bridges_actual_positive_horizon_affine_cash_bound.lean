-- Prove2me | Theorems.hex_0a.hex_97.Thm_LoeffenRenaud2010_Bridges_actual_positive_horizon_affine_cash_bound
-- name    : LoeffenRenaud2010.Bridges.actual_positive_horizon_affine_cash_bound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:20:15.354968+00:00
-- url     : https://prove2.me/theorems/0a97fbaa-1edf-5cc5-84f7-902cc2baec78
-- title:
--   Actual affine cash and ruin payoff bound at every positive horizon
-- statement:
--   At any strictly positive real horizon, upper-localize the original reserve and pass the capped cash budget to the original cash paid before the horizon plus the penalty at or before it. This is the deterministic-horizon estimate without a lattice restriction on time.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_positive_horizon_affine_cash_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q) (S K : ℝ) (hK : 0 < K) (hK1 : K ≤ 1)
    (hm : LoeffenRenaud2010.finiteMean X.ν) (w : ℝ → ℝ)
    (L : ℝ) (hL : 0 < L) (hC2 : ContDiff ℝ 2 w)
    (hN : ∀ x ≤ -L, w x = S+K*x)
    (hA : ∀ x, S+K*x ≤ w x)
    (hG : ∀ x ≥ (0 : ℝ), 1 ≤ deriv w x ∧
      X.GeneratorIntegrable w x ∧ X.generator w x ≤ q*w x)
    (x : ℝ) (hx : 0 ≤ x) (D : ℝ≥0 → Ω → ℝ)
    (hD : LoeffenRenaud2010.admissible X x D) (T : ℝ≥0) (hT : 0 < T) :
    ((∫⁻ ω, ∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T:ℝ),
      ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D ω) ∂P) : EReal) +
    (fun r : ℝ => (r : EReal))
      ((∫ ω, ({z | ruinTime X x D z ≤ (T:ℝ≥0∞)} : Set Ω).indicator
           (LoeffenRenaud2010.discountedTerminal X q x S K D) ω ∂P) -
         |S| * Real.exp (-(q*(T:ℝ)))) ≤ (w x : EReal) := by
  sorry
