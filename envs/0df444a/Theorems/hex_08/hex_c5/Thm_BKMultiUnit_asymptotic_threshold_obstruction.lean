-- Prove2me | Theorems.hex_08.hex_c5.Thm_BKMultiUnit_asymptotic_threshold_obstruction
-- name    : BKMultiUnit.asymptotic_threshold_obstruction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:21:22.09412+00:00
-- url     : https://prove2.me/theorems/08c5d86c-84f4-5b1c-bf7f-8cd8cd07c0dd
-- title:
--   A truncated witness excluding all supplies above a given ratio
-- statement:
--   Let $F$ be supported below a positive monopoly reserve $a$ with endpoint mass $1/a\le\alpha$. Fix $\sigma>0$, $x\ge0$, and $0<y<\Gamma$. Suppose some $\eta>0$ satisfies
--   $$
--   \Pr_F[V\ge y/u]\le \frac{u}{1+x+\eta}\qquad(\sigma\le u\le1).
--   $$
--   For all sufficiently large $n$, no supply $s\in[\sigma n,n]$ and bidder increment $k\le xn$ meets the target at $F$ when $\alpha n\le m\le n$. This gives a lower bound that is uniform over the choice of supply.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, proof of Theorem 5.2, Appendix E.3, case (i.c) and the lower-bound argument, pp. 52–53; Theorem 4.2, Appendix E.1.

import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem BKMultiUnit.asymptotic_threshold_obstruction (μ : Measure ℝ) [IsProbabilityMeasure μ] {a Γ α σ x η y : ℝ}
    (ha : 0 < a) (hcap : ∀ᵐ v ∂μ, v ≤ a) (hp : μ.real (Ici a) = 1/a)
    (hr : IsMonopolyReserve μ a) (hα : 1/a ≤ α) (hσ : 0 < σ)
    (hx : 0 ≤ x) (hη : 0 < η) (hy : 0 < y) (hyΓ : y < Γ)
    (ht : ∀ u ∈ Icc σ 1, μ.real (Ici (y/u)) ≤ u/(1+x+η)) :
    ∀ᶠ n : ℕ in atTop, ∀ m s k : ℕ, α*n ≤ m → m ≤ n → σ*n ≤ s → s ≤ n → (k:ℝ) ≤ x*n →
      ¬ ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n+k) μ := by sorry
