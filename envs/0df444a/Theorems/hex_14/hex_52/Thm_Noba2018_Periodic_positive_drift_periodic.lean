-- Prove2me | Theorems.hex_14.hex_52.Thm_Noba2018_Periodic_positive_drift_periodic
-- name    : Noba2018.Periodic.positive_drift_periodic
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T19:52:07.512848+00:00
-- url     : https://prove2.me/theorems/14529176-aab2-538e-904b-e285e5ebdc76
-- title:
--   Positive deterministic drift: periodic zero-barrier optimality and convergence
-- statement:
--   For a positive deterministic-drift risk process with zero Gaussian coefficient and zero Lévy measure, take a right-continuous complete filtration and an independent positive-rate Poisson observation clock. Let $q>0$, and let $W,V$ be the scales of discounts $q,q+r$. The selected periodic barrier is zero. At every nonnegative initial reserve $x$, paying the full available reserve at every observation is admissible and optimal, and its expected discounted dividends and analytic scale profile are both
--   $$\frac{r}{q+r}\left(x+\frac{c}{q}\right),$$
--   where $c>0$ is the drift.
-- source:
--   Noba et al. (2018), Sections 2–6; explicit deterministic positive-drift extension of the initial model wording, derived here.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

namespace Noba2018.Periodic

theorem positive_drift_periodic {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (V : ℝ → ℝ) (hV : IsScaleFunction L (q+r) V) :
    candidate L q r W = 0 ∧
    ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x 0 T) ∧
      actualBarrier L q x 0 T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (r/(q+r)*(x+L.c/q)) ∧
      profile L q r W V 0 x = r/(q+r)*(x+L.c/q) := by
  sorry

end Noba2018.Periodic
