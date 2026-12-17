-- Prove2me | Theorems.hex_3e.hex_fa.Thm_PrivPrivSPA_calibrate_frontier_price
-- name    : PrivPrivSPA.calibrate_frontier_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T17:57:55.583653+00:00
-- url     : https://prove2.me/theorems/3efa5785-e193-5b0b-a778-7068e794a437
-- title:
--   Interval calibration for a designated high bidder
-- statement:
--   Fix a bidder $k$, probability $p$, and target $l<R<h$. There is an interval $(a,b)\subset(l,h)$ such that for independent uniform signals on this interval, $$(1-p)\mathbb E[\operatorname{secmax}(s)] + p\mathbb E[\max_{j\ne k}s_j]=R.$$ This calibrates the second price when bidder $k$ sometimes receives a separate high signal.
-- source:
--   Liu et al., https://arxiv.org/pdf/2604.24530v2, Appendix C, pp. 31–32, common and single-active components and price calibration for Theorem 5.1. Adapted construction.

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}

theorem PrivPrivSPA.calibrate_frontier_price {N : ℕ} (hN : 2 ≤ N) (k : Fin N) (lo R hi p : ℝ)
    (hl : lo < R) (hh : R < hi) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ a b : ℝ, lo < a ∧ a < b ∧ b < hi ∧
      let μ := Measure.pi (fun _ : Fin N => uniformIoo a b)
      (1-p) * (∫ s, secmax s ∂μ) + p * (∫ s, ⨆ j : {j : Fin N // j ≠ k}, s j ∂μ) = R := by sorry
