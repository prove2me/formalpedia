-- Prove2me | Theorems.hex_22.hex_3f.Thm_QSpeedupDepth_lemma_4_3
-- name    : QSpeedupDepth.lemma_4_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:14.342877+00:00
-- url     : https://prove2.me/theorems/223fd591-1bfa-5e3c-8209-81dbe2251313
-- title:
--   Lemma 4.3 (p. 8): heavy variable warm-up, E[W_i] ≥ (dt ln(1/δ))^{−Ω(2^d)} (corrected: 1 + ln(1/δ))
-- statement:
--   There is an absolute $c>0$ such that for all $N$, $t,d\ge1$, every $t$-parallel $d$-round algorithm with $\delta=\min\{\Pr[\mathrm{Acc}_f],\Pr[\mathrm{Rej}_f]\}>0$ has a coordinate $i$ with $\mathbb E_x[W_i(x)]\ge\big(dt(1+\ln(1/\delta))\big)^{-c\,2^d}$.
--
--   Differences from the source:
--   - correction: log(1/δ) / ln(N/δ) / log N inside the bound → 1 + log(·) (natural log); reason: the printed form is false at the boundary: for the x_1 algorithm (the 1-query algorithm on N = 1 bit with U_1|0⟩ = |1⟩|−⟩ and M_0 = |1,+⟩⟨1,+| computes f(x) = x_1 exactly, with W_1 ≡ 1 and Pr[Acc] = Pr[Rej] = 1/2), (dt ln(1/δ))^{−c·2^d} = (ln 2)^{−2c} > 1 for every c > 0 while E[W_1] = 1; for δ ≤ 1/2 and N ≥ 2 the two forms agree up to the absolute constants
--   - reading: −Ω(2^d) → explicit absolute constants, quantified before N, t, d and the algorithm; reason: convention R1: O, Ω, poly stand for absolute constants
--   - encoding: δ := min{Pr[Acc_f], Pr[Rej_f]} (bound degenerates to 0 at δ = 0) → hypothesis 0 < A.deltaAR; reason: at δ = 0 the printed bound is 0 (log(1/δ) = ∞) and the claim is empty, while Lean's log 0 = 0 would turn it into a false claim
--   - encoding: t, d (implicitly ≥ 1) → hypotheses 1 ≤ t, 1 ≤ d; reason: standing assumption of the paper (t queries per round, d rounds); excludes only degenerate algorithms that make no query
--   - encoding: |0⟩, unitaries U_r, measurement operator M_0 (Definition 5.3) → ParallelQueryAlg: a starting unit vector init, linear isometry equivalences U, a linear contraction M0 on (ℂ^{[N]}⊗ℂ²)^{⊗t}⊗ℂ^{anc}; indices Fin N; rounds 1-based; reason: U_1|0⟩ ranges over all unit vectors, and a measurement operator is exactly a contraction, so the class of algorithms and their states, weights and acceptance probabilities are the same
-- source:
--   arXiv:2608.19158v1, Lemma 4.3, p. 8

import Mathlib
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel

set_option autoImplicit false

namespace QSpeedupDepth

/-- **Lemma 4.3** (heavy variables, warm-up; arXiv:2608.19158v1, p. 8). A `t`-parallel `d`-round
algorithm with `δ = min{Pr[Acc_f], Pr[Rej_f]} > 0` has a coordinate with
`E_x[W_i(x)] ≥ (d t (1 + ln(1/δ)))^{−c 2^d}` (`c` absolute). -/
theorem lemma_4_3 : ∃ c : ℝ, 0 < c ∧ ∀ (N t d : ℕ), 1 ≤ t → 1 ≤ d →
    ∀ A : ParallelQueryAlg N t d, 0 < A.deltaAR →
      ∃ i : Fin N, ((d : ℝ) * t * (1 + Real.log (1 / A.deltaAR))) ^ (-(c * 2 ^ d)) ≤ A.EW i := by sorry

end QSpeedupDepth
