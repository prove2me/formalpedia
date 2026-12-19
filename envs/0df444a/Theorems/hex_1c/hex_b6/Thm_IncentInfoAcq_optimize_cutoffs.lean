-- Prove2me | Theorems.hex_1c.hex_b6.Thm_IncentInfoAcq_optimize_cutoffs
-- name    : IncentInfoAcq.optimize_cutoffs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:24:26.373152+00:00
-- url     : https://prove2.me/theorems/1cb6142c-4254-5ad0-8401-26cc1d11ad3e
-- title:
--   The first elasticity-threshold crossing maximizes precision among cutoffs
-- statement:
--   Assume increasing elasticity above one, lower semicontinuous cost eventually uniformly above the budget, and a well-posed precision choice. Suppose some cutoff induces positive precision. There is a least participating cutoff $\bar d$ and a least $D\ge\bar d$ with $\lambda(D)D\ge\eta^{-1}(1)$. It satisfies
--   $$\lambda(d)\le\lambda(D)\qquad(d\ge0).$$
--
--   This solves the principal's problem restricted to the family of cutoff transfers.
-- source:
--   Fan Wu, Incentivizing Information Acquisition, https://arxiv.org/pdf/2410.13978v5, Appendix C, Step 2 of the sufficiency proof, pp. 48–49; cost bound from footnote 18.

import Definitions.hex_4e.hex_f4.Def_IncentInfoAcq_OptimalCutoff
open IncentInfoAcq MeasureTheory Set Filter Topology

theorem IncentInfoAcq.optimize_cutoffs (ϕ : ℝ → ℝ) (hϕ : IsSignalDensity ϕ) (ha : IncreasingElasticityAbove ϕ 1)
    (c : ℝ → ℝ) (hc : LowerSemicontinuousOn c (Ici 0)) (hwp : WellPosed ϕ c)
    (hlim : ∃ L : ℝ, 1 < L ∧ ∀ᶠ μ in atTop, L ≤ c μ)
    (hpos : ∃ d : ℝ, 0 ≤ d ∧ 0 < inducedPrecision ϕ c (cutoff d)) :
    ∃ D : ℝ, IsDstar ϕ c D ∧ ∀ d : ℝ, 0 ≤ d →
      inducedPrecision ϕ c (cutoff d) ≤ inducedPrecision ϕ c (cutoff D) := by sorry
