-- Prove2me | Theorems.hex_1c.hex_86.Thm_ShapleyFair_corollary_A_2
-- name    : ShapleyFair.corollary_A_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:50.476149+00:00
-- url     : https://prove2.me/theorems/1c865997-9165-5884-85bd-633e949228cc
-- title:
--   Corollary A.2 — all sampled Shapley estimates concentrate simultaneously
-- statement:
--   Two clauses. Running time: the Appendix A estimator takes at most $c(n+m+1/\epsilon+\log(1/\delta)+1)^d$ unit-cost steps, for constants independent of the instance. Accuracy: using the same Appendix A sample tuple for every agent, all estimates simultaneously lie in their $(1\pm\epsilon/3)$ intervals with probability at least $1-\delta$.
--
--   Differences from the source:
--   - reading: estimates for every agent are not explicit about sample sharing → all agents use the same tuple of independent permutations; reason: this is the natural algorithm and the union bound requires no independence across agents.
--   - reading: computable in time polynomial in n, m, 1/ε and log(1/δ), with no machine model → estimatorCost (unit-cost oracle model: one step per welfare query f(S), permutation entry and real arithmetic operation) is at most c(n + m + 1/ε + log(1/δ) + 1)^d for constants c, d independent of the instance; reason: Appendix A (p. 23) assumes coalition welfare maximization is polynomial-time and counts the algorithm in such evaluations; the source has no bit model for real-valued concave valuations.
--   - encoding: the printed real-valued sample count T → its natural-number ceiling; reason: a sample tuple has integral length.
-- source:
--   arXiv:2606.16743v1, Corollary A.2, p. 23

import Definitions.hex_ef.hex_84.Def_ShapleyFair_SamplingModel

noncomputable section

namespace ShapleyFair

/-- Corollary A.2: the same sampled permutations estimate all agents simultaneously. The first
clause is the polynomial running time in the unit-cost oracle model of Appendix A
(`estimatorCost`), with constants independent of the instance. -/
theorem corollary_A_2 :
    (∃ c d : ℕ, ∀ n m : ℕ, ∀ ε δ : ℝ, 0 < n → 0 < ε → 0 < δ ∧ δ < 1 →
      (estimatorCost n (sampleCount n ε δ) : ℝ) ≤
        c * ((n : ℝ) + m + 1 / ε + Real.log (1 / δ) + 1) ^ d) ∧
    ∀ {n m : ℕ}, 0 < n → ∀ I : Instance n m, IsConcaveInstance I → ∀ ε δ : ℝ,
    0 < ε → 0 < δ ∧ δ < 1 →
    let T := sampleCount n ε δ
    uniformProbability {ω : SampleSpace n T | ∀ i,
      (1 - ε / 3) * shapleyValue I i ≤ sampleEstimate I ω i ∧
      sampleEstimate I ω i ≤ (1 + ε / 3) * shapleyValue I i} ≥
      1 - δ := by sorry

end ShapleyFair
