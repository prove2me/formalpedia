-- Prove2me | Theorems.hex_13.hex_45.Thm_MultiunitProphetEVT_proposition_6_3
-- name    : MultiunitProphetEVT.proposition_6_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:56:37.002966+00:00
-- url     : https://prove2.me/theorems/134555b8-207c-5649-854b-8b2495d5c7f7
-- title:
--   Proposition 6.3 — Fréchet case: $V^{dp}(n,k)\sim \frac{v_k}{(1-\gamma)^\gamma}F^{\leftarrow}(1-\frac1n)$ (corrected: non-degenerate extreme value condition)
-- statement:
--   Let $F$ be a distribution over $\mathbb R_+$ in $D_\gamma$ with $\gamma\in(0,1)$. Then for every $k\ge1$,
--   $$V^{dp}(n,k)=\frac{v_k}{(1-\gamma)^\gamma}\,F^{\leftarrow}\Big(1-\frac1n\Big)\,[1+o(1)]\qquad(n\to\infty),$$
--   where $\{v_k\}$ is the sequence of Theorem 3.1 (whose existence is part of the claim).
--
--   Differences from the source:
--   - encoding: F a distribution over R+ → μ a probability measure on ℝ with μ(−∞, 0) = 0; reason: Lean convention; the same laws
--   - correction: F satisfies the extreme value condition (Definition 2.1: (M_n − b_n)/a_n converges in distribution) with index γ → InD μ (evdCDF γ): a_n > 0 and F^n(a_n x + b_n) → G_γ(x) for every x; reason: Definition 2.1 as printed omits non-degeneracy and a_n > 0, so every F satisfies it (b_n = 0, a_n → ∞ gives the limit δ_0) and 'the extreme value index γ' is undefined; the paper's own eqs. (2)–(3) and the class D_γ (PDF 5) fix the intended reading; no law with a non-degenerate limit is excluded (the location-scale family is absorbed into a_n, b_n)
--   - encoding: f = c·g·[1 + o(1)] as n → ∞ → (f − c·g) =o[atTop] g; reason: the same statement: c ≠ 0, and o(g) at points where g = 0 forces f = 0 there
--   - encoding: F←(1 − 1/n) → U μ n = sInf {x | 1 − 1/n ≤ cdf μ x}; reason: the paper's infimum for n ≥ 2 (level in (0,1)); only large n matter in atTop limits
--   - encoding: {v_k} obtained recursively as in Theorem 3.1 → ∃ v, IsVSeq γ v ∧ …; reason: IsVSeq determines v_k for every k ≥ 1 (v_1 = 1, v_k − v_{k−1} the unique positive root), so ∃ is the same as 'the sequence'; existence and uniqueness of the roots become part of the claim, as in the source
-- source:
--   Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value Asymptotics, arXiv:2602.18756v2, Proposition 6.3, p. 12 (PDF 12)

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_62.hex_cf.Def_MultiunitProphetEVT_DPValue
import Definitions.hex_e2.hex_a3.Def_MultiunitProphetEVT_VSeq

namespace MultiunitProphetEVT

open MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- **Proposition 6.3** (Kong and Murthy, Multiunit I.I.D. Prophet Inequalities via Extreme Value
Asymptotics, arXiv:2602.18756v2, Proposition 6.3, p. 12 (PDF 12)). Let `F` be a distribution
over `ℝ₊` satisfying the extreme value condition with `γ ∈ (0, 1)`. Then for any `k ≥ 1`,
`V^dp(n, k) = v_k/(1 − γ)^γ · F←(1 − 1/n) [1 + o(1)]` as `n → ∞`, with `{v_k}` from Theorem 3.1.

**Formalization Note.** `f = c·g·[1 + o(1)]` is `f − c·g = o(g)` (`=o[atTop]`), which is the
same statement since `c = v_k/(1 − γ)^γ ≠ 0`. `F←(1 − 1/n)` is `U μ n`. Finite mean is not
assumed: it follows from `F` over `ℝ₊` and `γ < 1`. The existence of `{v_k}` (`IsVSeq`) is part of
the claim. -/
theorem proposition_6_3 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ)) :
    ∃ v : ℕ → ℝ, IsVSeq γ v ∧ ∀ k : ℕ, 1 ≤ k →
      (fun n : ℕ => dpVal μ n k - v k / (1 - γ) ^ γ * U μ n)
        =o[atTop] (fun n : ℕ => U μ n) := by sorry

end MultiunitProphetEVT
