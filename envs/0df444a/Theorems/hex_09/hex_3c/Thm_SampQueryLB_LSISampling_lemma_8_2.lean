-- Prove2me | Theorems.hex_09.hex_3c.Thm_SampQueryLB_LSISampling_lemma_8_2
-- name    : SampQueryLB.LSISampling.lemma_8_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:36:47.430313+00:00
-- url     : https://prove2.me/theorems/093ca694-3fad-5380-b5c3-d9d739f44311
-- title:
--   Lemma 8.2 — the capped hinge $h_t$ is even, $C^\infty$, $0\le h_t\le4t^2$, exact away from the kinks, $\|h_t-\hat h_t\|_\infty\le2\eta$, $\|h_t'\|_\infty\le2t$, $\|h_t''\|_\infty\le Ct^2$
-- statement:
--   Fix $\eta=10^{-3}$ and a nonnegative even function $\varrho\in C_c^\infty((-1,1))$ with $\int_{\mathbb R}\varrho(v)\,dv=1$. For $t\ge4$ let $w=\eta/t$, $\varrho_w(v)=\frac1w\varrho(\frac vw)$, and define the sharp hinge and the capped hinge (Definition 8.1)
--   $$\hat h_t(s)=2t\big((|s|-t)_+-(|s|-3t)_+\big),\qquad h_t=\hat h_t*\varrho_w,$$
--   where $a_+=\max\{a,0\}$.
--
--   **Lemma 8.2 (Properties of the capped hinge).** The function $h_t$ is even and belongs to $C^\infty(\mathbb R)$. It satisfies $0\le h_t\le4t^2$ and
--   $$h_t(s)=\begin{cases}0,&|s|\le t-w,\\ 2t(|s|-t),&t+w\le|s|\le3t-w,\\ 4t^2,&|s|\ge3t+w.\end{cases}$$
--   Moreover, $\|h_t-\hat h_t\|_\infty\le2\eta$, $\|h_t'\|_\infty\le2t$, and $\|h_t''\|_\infty\le Ct^2$, where $C$ depends only on the fixed mollifier.
--
--   The hinge is the angular profile of the hidden-cap perturbation: it vanishes on $[-t,t]$, is linear up to $3t$ and constant beyond, so that the tilt $e^{h_t}$ turns a Gaussian tail into a shifted Gaussian.
--
--   **Formalization Note.** $C$ is chosen after $\varrho$ and before $t$; the statement is for every real $t\ge4$. The sup-norm bounds are pointwise bounds for every $s$; $h_t'$, $h_t''$ are `deriv` and its iterate.
-- source:
--   Zhou, Suzuki, Towards the Query Complexity of Sampling under Strong Log-Concavity and Log-Sobolev Inequalities, arXiv:2611.05813 (held version dated November 3, 2026, sha256 966f8fc0…184c), p. 68, Lemma 8.2 (PDF p. 71); Definition 8.1, p. 67

import Mathlib
import Definitions.hex_83.hex_a6.Def_LogConcaveQuery
import Definitions.hex_1a.hex_c0.Def_SampQueryLB_LSISampling_Inequalities
import Definitions.hex_e9.hex_c2.Def_SampQueryLB_LSISampling_HiddenCap

open MeasureTheory
open scoped ContDiff

namespace SampQueryLB.LSISampling

theorem lemma_8_2 (ϱ : ℝ → ℝ) (hϱ : IsMollifier ϱ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t →
      ContDiff ℝ ∞ (hinge ϱ t) ∧
      (∀ s, hinge ϱ t (-s) = hinge ϱ t s) ∧
      (∀ s, 0 ≤ hinge ϱ t s ∧ hinge ϱ t s ≤ 4 * t ^ 2) ∧
      (∀ s, |s| ≤ t - capWidth t → hinge ϱ t s = 0) ∧
      (∀ s, t + capWidth t ≤ |s| → |s| ≤ 3 * t - capWidth t → hinge ϱ t s = 2 * t * (|s| - t)) ∧
      (∀ s, 3 * t + capWidth t ≤ |s| → hinge ϱ t s = 4 * t ^ 2) ∧
      (∀ s, |hinge ϱ t s - sharpHinge t s| ≤ 2 * eta) ∧
      (∀ s, |deriv (hinge ϱ t) s| ≤ 2 * t) ∧
      (∀ s, |deriv (deriv (hinge ϱ t)) s| ≤ C * t ^ 2) := by sorry

end SampQueryLB.LSISampling
