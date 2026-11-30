-- Prove2me | Theorems.hex_46.hex_51.Thm_BrickworkPorterThomas_Convergence_analytic_core
-- name    : BrickworkPorterThomas.Convergence.analytic_core
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:38.969333+00:00
-- url     : https://prove2.me/theorems/46513787-9472-5832-bc9d-41a6b9a0eb64
-- title:
--   Moment matching plus translation regularity bounds total variation
-- statement:
--   Let $\mu$ and $\nu$ be probability measures on $\mathbb R$ supported in $[0,1]$, let $k\ge 2$ be an integer and $d\ge 2$ real. Write $m_j(\mu)=\int x^j\,d\mu$. Assume:
--
--   1. the first $k$ moments agree up to $d^{-k}$: $|m_j(\mu)-m_j(\nu)|\le d^{-k}$ for $0\le j\le k$;
--   2. $\nu$ has Porter–Thomas-type moments: $m_j(\nu)\le j!/d^j$ for $0\le j\le k$;
--   3. both measures are regular at scale $1/d$ under translations: for every $s\in\mathbb R$, $d_{TV}(\mu,\mu(\cdot-s))\le A\,d\,|s|$ and likewise for $\nu$, with a constant $A>0$.
--
--   Then there is a constant $C$ depending only on $A$ such that
--
--   $$
--   d_{TV}(\mu,\nu)\le C\sqrt{\frac{\log k}{k}} .
--   $$
--
--   This packages the analytic argument of Sections 3–5 of the source: low and intermediate frequencies of the characteristic function are controlled by the moments (Lemmas 4.1, 4.3, A.1 and the three-circle theorem), and high frequencies are removed by smoothing, whose cost is controlled by the translation regularity (the role of Theorem 5.1).
--
--   **Formalization Note** The regularity hypothesis is phrased through total variation under translation, a form satisfied by mixtures of scaled Beta laws, so no density of $\mu$ is required.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 3.1 proof (pp. 8–9), Lemmas 4.1, 4.3, Theorem 5.1

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem analytic_core : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Measure ℝ) (k : ℕ) (d : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 → ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 → 2 ≤ k → 2 ≤ d →
      (∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹) →
      (∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist μ (μ.map (· + s)) ≤ A * d * |s|) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist ν (ν.map (· + s)) ≤ A * d * |s|) →
      FoundationsRL.DECLower.tvDist μ ν ≤ C * Real.sqrt (Real.log k / k) := by sorry

end BrickworkPorterThomas.Convergence
