-- Prove2me | Theorems.hex_36.hex_73.Thm_QSpeedupDepth_theorem_9
-- name    : QSpeedupDepth.theorem_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:40.568363+00:00
-- url     : https://prove2.me/theorems/367321a1-ddd0-56fa-bef0-6ac69a338c6d
-- title:
--   Theorem 9 (p. 34): η-regular parallel algorithms with η ≤ 2^{−Ω(d²)}(t log(1/δ)/ε)^{−Ω(d)} concentrate (corrected: 1 + log(1/δ))
-- statement:
--   There is an absolute constant $C>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm $A$ with acceptance probability $f$, all $\varepsilon>0$ and $\delta\in(0,1]$: if $A$ is $\eta$-regular ($\mathbb E_x[W_i(x)]\le\eta$ for all $i$) with
--   $$\eta\le 2^{-Cd^2}\Big(\frac{t\,(1+\ln(1/\delta))}{\varepsilon}\Big)^{-Cd},$$
--   then $\Pr_x\big[|f(x)-\mathbb E f|\ge\varepsilon\big]\le\delta$.
--
--   Differences from the source:
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: as δ → 1 the printed threshold 2^{−Ω(d²)}(t log(1/δ)/ε)^{−Ω(d)} tends to ∞ for any fixed constants, so with ε = 1/2 and δ close enough to 1 the x_1 algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2) is regular for it while Pr[|f − E f| ≥ 1/2] = 1 > δ; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - reading: 2^{−Ω(d²)}, (·)^{−Ω(d)} → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ > 0 → 0 < δ ≤ 1; reason: for δ ≥ 1 the conclusion is trivial (a probability ≤ 1, or a guarantee on a fraction 1 − δ ≤ 0) and log(1/δ) turns negative
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Theorem 9, p. 34

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Theorem 9** (Theorem 4 with ε-dependence; arXiv:2608.19158v1, p. 34). If a `t`-parallel
`d`-round algorithm is `η`-regular with `η ≤ 2^{−C d²} · (t (1 + ln(1/δ))/ε)^{−C d}` then
`Pr_x[|f(x) − E f| ≥ ε] ≤ δ` (`C` absolute; `ε > 0`, `δ ∈ (0, 1]`). -/
theorem theorem_9 : ∃ C : ℝ, 0 < C ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ (A : ParallelQueryAlg N t d) (ε δ : ℝ), 0 < ε → 0 < δ → δ ≤ 1 → ∀ η : ℝ, A.IsRegular η →
      η ≤ (2 : ℝ) ^ (-(C * (d : ℝ) ^ 2)) * ((t : ℝ) * (1 + Real.log (1 / δ)) / ε) ^ (-(C * d)) →
      A.devProb ε ≤ δ := by sorry

end QSpeedupDepth
