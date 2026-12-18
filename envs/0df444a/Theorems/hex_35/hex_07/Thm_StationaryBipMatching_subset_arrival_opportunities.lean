-- Prove2me | Theorems.hex_35.hex_07.Thm_StationaryBipMatching_subset_arrival_opportunities
-- name    : StationaryBipMatching.subset_arrival_opportunities
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:59.924918+00:00
-- url     : https://prove2.me/theorems/35070bd4-1f89-5131-9ad5-c3c098ae18ed
-- title:
--   Poisson arrivals that find a live offline neighbor
-- statement:
--   For online type $j$ and offline subset $H$, let $N(T)$ count arrivals of type $j$ up to $T$ that find a surviving earlier arrival in $H$, regardless of matching. For $T\ge0$,
--   $$\mathbb E[N(T)]\le \gamma_j T\left(1-\exp\left(-\sum_{i\in H}\lambda_i/\mu_i\right)\right).$$
--
--   This bound on opportunities applies to every matching, including one chosen with advance knowledge of departures. For negative horizons both sides are zero.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix C.1, pp. 29–30, equation (32) and the subsequent PASTA argument for the subset constraint; Lemma A.7.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open MeasureTheory DynStochMatching.Reward StationaryBipMatching
open scoped ENNReal Classical

theorem StationaryBipMatching.subset_arrival_opportunities {m k : ℕ} (M : Market m k) (H : Finset (Fin m)) (T : ℝ) (j : Fin k) :
    (∫⁻ ω, ∑' b : ℕ,
      let t := arrivalTime M.toInstance.toMarkedPoissonData ω b
      if arrivalType M.toInstance.toMarkedPoissonData ω b = some (Fin.natAdd m j) ∧ t ≤ T ∧
        (∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < t ∧ t ≤ departureTime M.toInstance ω a) then (1 : ℝ≥0∞) else 0 ∂seedLaw) ≤
      ENNReal.ofReal (M.onRate j) * ENNReal.ofReal T *
      ENNReal.ofReal (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i))) := by sorry
