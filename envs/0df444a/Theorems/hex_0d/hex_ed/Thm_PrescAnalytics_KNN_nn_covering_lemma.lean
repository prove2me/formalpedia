-- Prove2me | Theorems.hex_0d.hex_ed.Thm_PrescAnalytics_KNN_nn_covering_lemma
-- name    : PrescAnalytics.KNN.nn_covering_lemma
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:22:53.474697+00:00
-- url     : https://prove2.me/theorems/0ded2925-ec31-52a1-a952-d4ed4589494f
-- title:
--   Covering lemma for nearest-neighbour balls: $\nu\{x\ne z: \|x-z\|\le r(x)\}\le\gamma_d\,p$
-- statement:
--   For every dimension $d$ there is an integer $\gamma_d$ with the following property. Let $\nu$ be any measure on $\mathbb R^d$, let $r:\mathbb R^d\to\mathbb R$ be any function and $p\in[0,\infty]$ such that every open ball $B(x,r(x))$ has $\nu(B(x,r(x)))\le p$. Then for every $z\in\mathbb R^d$
--
--   $$\nu\big(\{x\ne z:\ \|x-z\|\le r(x)\}\big)\le \gamma_d\,p .$$
--
--   (For non-measurable sets, $\nu$ is the outer measure.) The proof covers $\mathbb R^d\setminus\{z\}$ by finitely many cones with apex $z$ and opening angle below $60^\circ$: within one cone, if $x$ has $z$ in its closed ball then every cone point at most as far from $z$ as $x$ lies in the open ball $B(x,r(x))$, so the cone part has mass at most $p$. The lemma controls how many query points can have a given sample point among their nearest neighbours, and is what allows integrating Chebyshev bounds over $x$.
-- source:
--   Walk (2010), proof of Theorem 5 (covering lemma for nearest neighbors), p. 24; cf. Györfi–Kohler–Krzyżak–Walk, A Distribution-Free Theory of Nonparametric Regression (2002), Lemma 6.2 and Corollary 6.1 (cone covering)

import Mathlib
import Definitions.hex_c0.hex_ca.Def_PrescAnalytics_KNN_Basic

open MeasureTheory ProbabilityTheory Filter Topology
namespace PrescAnalytics.KNN

theorem nn_covering_lemma (d : ℕ) :
    ∃ γ : ℕ, ∀ (ν : Measure (EuclideanSpace ℝ (Fin d))) (r : EuclideanSpace ℝ (Fin d) → ℝ)
      (p : ENNReal), (∀ x, ν (Metric.ball x (r x)) ≤ p) →
      ∀ z, ν {x | x ≠ z ∧ dist x z ≤ r x} ≤ γ * p := by sorry

end PrescAnalytics.KNN
