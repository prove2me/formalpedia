-- Prove2me | Theorems.hex_39.hex_0e.Thm_SelectiveDisclosure_split_realization
-- name    : SelectiveDisclosure.split_realization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:47:19.697597+00:00
-- url     : https://prove2.me/theorems/390ea92a-da2a-5128-9012-5838457050fe
-- title:
--   Splitting lemma: finite Bayes-plausible splits are induced by experiments
-- statement:
--   This is the finite *splitting lemma* (Bayes plausibility is the only restriction on the distributions of posteriors an experiment can induce), in the form used to realize the sender's initial experiment in the equilibrium construction for Theorem 3 (Appendix G).
--
--   Let $\Theta$ be a finite state space and $\mu\in\Delta(\Theta)$ a belief. Let $K\in\mathbb N$, weights $w_0,\dots,w_{K-1}\ge 0$ and beliefs $b_0,\dots,b_{K-1}\in\Delta(\Theta)$ form a Bayes-plausible split of $\mu$:
--
--   $$
--   \sum_{i<K} w_i\, b_i(\theta)=\mu(\theta)\qquad\text{for every }\theta\in\Theta .
--   $$
--
--   Then there is an experiment $e:\Theta\to\Delta(\mathbb N)$ such that
--
--   1. outcome $i<K$ has unconditional probability $\sum_\theta \mu(\theta)\,e(i\mid\theta)=w_i$;
--   2. whenever $w_i\neq 0$, the Bayesian posterior after outcome $i$ is $b_i$, i.e. $\mu(\theta)e(i\mid\theta)/w_i=b_i(\theta)$;
--   3. every outcome $s\ge K$ has probability zero.
--
--   The result lets any finite split that attains a concavification be implemented as the initial experiment of a sender strategy.
--
--   **Formalization Note** Experiments have outcomes in $\mathbb N$; the posterior is `postOf μ e s`, Bayes' rule with the outcome probability in the denominator.
-- source:
--   Dai, Fudenberg, Pei (2026), Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914, Appendix G, proof of Theorem 3 (the initial experiment implementing the concavifying split); Section 3 (Bayes plausibility)

import Mathlib
import Definitions.hex_b6.hex_82.Def_SelectiveDisclosure_cavU

namespace SelectiveDisclosure

/-- **Splitting lemma.** Every finite Bayes-plausible split `(w, b)` of a belief `μ` is induced by
an experiment: outcome `i < K` has probability `w i` and posterior `b i`; outcomes `≥ K` have
probability zero. -/
theorem split_realization {Θ : Type*} [Fintype Θ] {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) {K : ℕ}
    (w : Fin K → ℝ) (b : Fin K → Θ → ℝ) (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, b i ∈ stdSimplex ℝ Θ)
    (hs : ∀ θ, ∑ i, w i * b i θ = μ θ) :
    ∃ e : Experiment Θ, (∀ i : Fin K, ∑ θ, μ θ * (e θ i).toReal = w i) ∧
      (∀ i : Fin K, w i ≠ 0 → postOf μ e i = b i) ∧
      (∀ s : ℕ, K ≤ s → ∑ θ, μ θ * (e θ s).toReal = 0) := by
  sorry

end SelectiveDisclosure
