-- Prove2me | Theorems.hex_3e.hex_fd.Thm_FoundationsML_MultiClass_confidence_rated_margin_normalization
-- name    : FoundationsML.MultiClass.confidence_rated_margin_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:25:19.838208+00:00
-- url     : https://prove2.me/theorems/3efd6ee1-e819-4aeb-bf65-754019a7e9b9
-- title:
--   WLOG normalization: $h_t\in[-1,1]$, $\alpha_t\ge0$, $\sum_t\alpha_t=1$ (Schapire–Singer, Sec. 5)
-- statement:
--   This is the normalization used to apply margin theory to confidence-rated boosting, from Section 5 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999 (p. 12). It states that one may assume without loss of generality that each weak hypothesis takes values in $[-1,+1]$, each weight $\alpha_t$ lies in $[0,1]$, and $\sum_t\alpha_t=1$.
--
--   **Setting.** Let $h_1,\dots,h_T$ be bounded real-valued functions on a domain $X$ with $|h_t(x)|\le B_t$ for constants $B_t>0$. Let $\alpha_1,\dots,\alpha_T$ be real weights, not all zero, and let
--   $$
--   f(x)=\sum_{t=1}^T\alpha_th_t(x)
--   $$
--   be the combined score, so that the final hypothesis is $H(x)=\operatorname{sign}(f(x))$.
--
--   **Statement.** There are a constant $c>0$, weights $\beta_1,\dots,\beta_T\in[0,1]$ with $\sum_t\beta_t=1$, and functions $g_1,\dots,g_T$ such that:
--
--   1. each $g_t$ is a nonzero scalar multiple of $h_t$ and takes values in $[-1,1]$;
--   2. for every $x$,
--   $$
--   \sum_{t=1}^T\beta_tg_t(x)=c\,f(x);
--   $$
--   3. for every $x$, $\big|\sum_t\beta_tg_t(x)\big|\le1$.
--
--   Since $c>0$, the normalized combination has the same sign as $f$ everywhere, so it defines the same classifier $H$. By item 3, the margin $y\sum_t\beta_tg_t(x)$ of a labeled example with $y\in\{-1,+1\}$ lies in $[-1,1]$, and it is positive exactly when $H$ classifies the example correctly. This is the normalization under which the margin bound of Theorem 8 (Appendix B) applies.
--
--   **Formalization Note.** The hypotheses are indexed by `Fin T`. A negative weight is absorbed into the sign of $g_t$, which corresponds to the source's remark that $-h$ may be added to $\mathcal H$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 12, Section 5 (rescaling of h_t and normalization of alpha_t; margin y f(x) in [-1,1]) and p. 37, Appendix B (negative weights via -h)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem confidence_rated_margin_normalization {X : Type*} (T : ℕ) (α : Fin T → ℝ) (h : Fin T → X → ℝ) (B : Fin T → ℝ)
    (hB : ∀ t, 0 < B t) (hb : ∀ t x, |h t x| ≤ B t) (hα : ∃ t, α t ≠ 0) :
    ∃ (c : ℝ) (β : Fin T → ℝ) (g : Fin T → X → ℝ), 0 < c ∧ (∀ t, 0 ≤ β t ∧ β t ≤ 1) ∧
      ∑ t, β t = 1 ∧ (∀ t x, |g t x| ≤ 1) ∧
      (∀ t, ∃ s : ℝ, s ≠ 0 ∧ ∀ x, g t x = s * h t x) ∧
      (∀ x, ∑ t, β t * g t x = c * ∑ t, α t * h t x) ∧
      (∀ x, |∑ t, β t * g t x| ≤ 1) := by sorry

end FoundationsML.MultiClass
