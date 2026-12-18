-- Prove2me | Theorems.hex_26.hex_8b.Thm_AnonPricingLarge_single_portfolio
-- name    : AnonPricingLarge.single_portfolio
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T20:31:16.773226+00:00
-- url     : https://prove2.me/theorems/268bc069-8f56-55ed-bbe0-4ec550597f33
-- title:
--   Finite triangular approximation to the single-unit benchmark
-- statement:
--   Choose positive monopoly-revenue masses $w_i$ and positive peak prices $v_i$ in finitely many classes. Suppose the sum of the masses of classes with peak at least $p$ is at most $R^*_1(p)$ for every $p>1$. Then the single-unit limiting revenue ratio is at least every positive $L$ satisfying
--   $$L\le\int_0^\infty\left(1-\exp\left[-\sum_{i:v_i\ge x}w_i/v_i\right]\right)dx.$$
--   This realizes finite approximations to the extremal revenue curve by actual large markets.
-- source:
--   Jin and Li, Anonymous Pricing in Large Markets, https://arxiv.org/pdf/2601.16488v1, Sections 3.2–3.4, equations (1), (2), (7) and the single-unit revenue formula on p. 17. Finite triangular realization of the limiting construction.

import Definitions.hex_91.hex_8a.Def_AnonPricingLarge_rho
import Definitions.hex_dc.hex_22.Def_AnonPricingLarge_RStar
open AnonPricingLarge MeasureTheory Set
open scoped ENNReal

theorem AnonPricingLarge.single_portfolio {n : ℕ} (hn : 0 < n) (w v : Fin n → ℝ) (hw : ∀ i, 0 < w i) (hv : ∀ i, 0 < v i)
    (hR : ∀ p : ℝ, 1 < p → (∑ i ∈ Finset.univ.filter (fun i => p ≤ v i), w i) ≤ RStar 1 p)
    (L : ℝ) (hL : 0 < L)
    (hval : ENNReal.ofReal L ≤ ∫⁻ x : ℝ in Ioi 0, ENNReal.ofReal
      (1-Real.exp (-(∑ i ∈ Finset.univ.filter (fun i => x ≤ v i), w i/v i)))) :
    ENNReal.ofReal L ≤ rho 1 := by sorry
