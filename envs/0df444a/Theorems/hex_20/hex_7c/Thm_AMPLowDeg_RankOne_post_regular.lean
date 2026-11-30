-- Prove2me | Theorems.hex_20.hex_7c.Thm_AMPLowDeg_RankOne_post_regular
-- name    : AMPLowDeg.RankOne.post_regular
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:22:24.657429+00:00
-- url     : https://prove2.me/theorems/207c5a96-4c94-50a9-844c-8385809c4d2b
-- title:
--   Regularity of the scalar posterior in the field variable
-- statement:
--   Fix $s>0$ and a probability measure $\pi$ on $\mathbb R$. For the scalar posterior $\pi_{s,h}(dx)=e^{hx-sx^2/2}\pi(dx)/Z_s(h)$ of (4.1) and its moments $\mu_k(h)=\int x^k\pi_{s,h}(dx)$:
--
--   1. $\pi_{s,h}$ is a probability measure and every polynomial is integrable against it;
--   2. $\mu_k$ is differentiable with $\mu_k'(h)=\mu_{k+1}(h)-\mu_1(h)\mu_k(h)$;
--   3. every $\mu_k$ is $C^\infty$ and all its derivatives grow at most polynomially in $h$;
--   4. the posterior mean is $\eta_s=\mu_1$;
--   5. under the product posterior $\bigotimes_i\pi_{s,h_i}$, $\int\prod_i\theta_i^{k_i}=\prod_i\mu_{k_i}(h_i)$.
--
--   These are the parts of Lemma A.6 used in the graph expansion (differentiation in $h$ at fixed $s$).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Lemma A.6 and its proof, pp. 23-24; eq. (4.1)

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem post_regular (π : Measure ℝ) [IsProbabilityMeasure π] (s : ℝ) (hs : 0 < s) :
    (∀ h : ℝ, IsProbabilityMeasure (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), Integrable (fun x : ℝ => x ^ k) (post π s h)) ∧
    (∀ (k : ℕ) (h : ℝ), HasDerivAt (muPost π s k)
      (muPost π s (k + 1) h - muPost π s 1 h * muPost π s k h) h) ∧
    (∀ k : ℕ, PolySmooth (muPost π s k)) ∧
    eta π s = muPost π s 1 ∧
    (∀ (n : ℕ) (k : Fin n → ℕ) (h : Fin n → ℝ),
      ∫ θ, ∏ i, θ i ^ k i ∂(Measure.pi fun i => post π s (h i)) = ∏ i, muPost π s (k i) (h i)) := by sorry

end AMPLowDeg.RankOne
