-- Prove2me | Theorems.hex_2f.hex_13.Thm_InterferenceDecision_fmc_mart_clt
-- name    : InterferenceDecision.fmc_mart_clt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:29:31.209195+00:00
-- url     : https://prove2.me/theorems/2f13ef7c-1e10-50e2-bb03-e1020fc68bf2
-- title:
--   Martingale CLT for finite Markov chains (Poisson-equation form)
-- statement:
--   Let $T$ be a transition matrix on a finite set $S$, let $\mu$ be an initial distribution, and let $(X_i)_{i\ge0}$ be the chain with $X_0\sim\mu$ and $X_{i+1}\sim T(X_i,\cdot)$. Let $h:S\to\mathbb R$ and write
--
--   $$(Th)(x)=\sum_{x'}T(x,x')h(x'),\qquad v(x)=(Th^2)(x)-\big((Th)(x)\big)^2,$$
--
--   so that $v(X_i)$ is the conditional variance of the martingale increment $h(X_{i+1})-(Th)(X_i)$. If $\frac1N\sum_{i<N}v(X_i)\to_p\sigma^2$ for some $\sigma^2\ge0$, then
--
--   $$\frac{1}{\sqrt N}\sum_{i<N}\big(h(X_i)-(Th)(X_i)\big)\;\Rightarrow\;N(0,\sigma^2).$$
--
--   Every centred function $F$ of an ergodic finite chain can be written as $F=h-Th$ (Poisson's equation), so this yields the Markov chain central limit theorems behind Theorems A.1 and 3.1; the hypothesis is supplied by a law of large numbers for $v$.
-- source:
--   Markov chain CLT via Poisson's equation and the martingale CLT (e.g. G. L. Jones, On the Markov chain central limit theorem, Probab. Surveys 1 (2004), Section 4); used for Theorems A.1 and 3.1 of Johari, Li, Murthy, Weintraub, arXiv:2410.06580v4

import Mathlib
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Martingale central limit theorem for a finite Markov chain in Poisson-equation form: let `T` be a
transition matrix, `h : S → ℝ`, and `v = T(h²) − (Th)²` the conditional variance of the martingale
increments `h(X_{i+1}) − (Th)(X_i)`. If `(1/N) ∑_{i<N} v(X_i) →p σ²`, then
`(1/√N) ∑_{i<N} (h − Th)(X_i) ⇒ N(0, σ²)`. -/
theorem fmc_mart_clt {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ)
    (hT : IsStochastic T) (μ : S → ℝ) (hμ : IsProbVec μ) (h : S → ℝ) (σ2 : ℝ) (hσ : 0 ≤ σ2)
    (hv : ConvInProb (Ω := fun N => Fin N → S)
      (fun N s => (if hN : 0 < N then μ (s ⟨0, hN⟩) else 1) *
        ∏ i : Fin N, if hi : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, hi⟩) else 1)
      (fun N s => (∑ i, (∑ x', T (s i) x' * h x' ^ 2 - (∑ x', T (s i) x' * h x') ^ 2)) / N) σ2) :
    ConvInLaw (Ω := fun N => Fin N → S)
      (fun N s => (if hN : 0 < N then μ (s ⟨0, hN⟩) else 1) *
        ∏ i : Fin N, if hi : (i : ℕ) + 1 < N then T (s i) (s ⟨i + 1, hi⟩) else 1)
      (fun N s => (∑ i, (h (s i) - ∑ x', T (s i) x' * h x')) / Real.sqrt N)
      (gaussianReal 0 σ2.toNNReal) := by sorry

end InterferenceDecision
