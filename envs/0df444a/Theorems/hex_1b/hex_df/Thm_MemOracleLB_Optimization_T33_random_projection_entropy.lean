-- Prove2me | Theorems.hex_1b.hex_df.Thm_MemOracleLB_Optimization_T33_random_projection_entropy
-- name    : MemOracleLB.Optimization.T33.random_projection_entropy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:58:03.892185+00:00
-- url     : https://prove2.me/theorems/1bdfc41d-0e53-5bff-b804-5ad93b81ba5d
-- title:
--   Averaged entropy of exposed rows (sampled form of Lemma 3.6)
-- statement:
--   Let $m\ge1$, $d=m+1$, and let $\mu_1,\dots,\mu_d$ be probability measures on $\mathbb R^d$ with finite Gaussian relative entropies $k_i$. For an index $r$ and $x\in\mathbb R^d$ let $K'(r,x)=\sum_{i\ne r}D_{\mathrm{KL}}((\Pi_x)_\#\mu_i\,\|\,\gamma_m)$ be the total entropy of the other rows in orthonormal coordinates on $x^\perp$ (the exposed laws). Suppose numbers $\Lambda_i$ satisfy, for every $i$ and every $x$,
--
--   $$
--   \frac1d\sum_{r\ne i}\int\bigl(\|x\|^2-\langle y/\|y\|,x\rangle^2\bigr)\,d\mu_r(y)\ \le\ \Lambda_i\|x\|^2,
--   $$
--
--   that is, $\mathbb E[\mathbf 1_{r\ne i}P_{V_r^\perp}]\preceq\Lambda_i I$ for a uniform index $r$ and $V_r=X_r/\|X_r\|$. Let $g_r$ be $\mu_r$-integrable functions, $a\ge0$ and $\eta>0$. Then there are $r$ and $x\ne0$ with
--
--   $$
--   g_r(x)+a\,K'(r,x)\ \le\ \frac1d\sum_{r}\int g_r\,d\mu_r\;+\;a\sum_i\Lambda_i k_i\;+\;\eta .
--   $$
--
--   This is the averaged entropy-reduction statement of Lemma 3.6 in a form that avoids measurability of the projected entropy: one samples many independent pairs $(r,x)$, applies the Gaussian Brascamp–Lieb inequality to the sampled projections, and uses the law of large numbers for the empirical projection average.
-- source:
--   Vempala, A Nearly Quadratic Lower Bound for Linear Optimization over Convex Bodies in the Membership Oracle Model (STOC 2027 #365), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/365.pdf, Lemma 3.6 and Case 1 of the proof of Theorem 3.3 (PDF pp.16-17, printed pp.15-16)

import Mathlib
import Definitions.hex_12.hex_f7.Def_MemOracleLB_Optimization_Probability

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal RealInnerProductSpace

namespace MemOracleLB.Optimization.T33

theorem random_projection_entropy {m : ℕ} (hm : 1 ≤ m) (μ : Fin (m + 1) → Measure (E (m + 1)))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) (hK : ∀ i, gaussianEntropy (μ i) ≠ ⊤)
    (Λ : Fin (m + 1) → ℝ)
    (hΛ : ∀ (i : Fin (m + 1)) (x : E (m + 1)),
      (∑ r ∈ Finset.univ.erase i, ∫ y, (‖x‖ ^ 2 - ⟪unit y, x⟫ ^ 2) ∂(μ r)) / (m + 1) ≤
        Λ i * ‖x‖ ^ 2)
    (g : Fin (m + 1) → E (m + 1) → ℝ) (hg : ∀ r, Integrable (g r) (μ r))
    (a : ℝ) (ha : 0 ≤ a) (η : ℝ) (hη : 0 < η) :
    ∃ (r : Fin (m + 1)) (x : E (m + 1)), x ≠ 0 ∧
      g r x + a * ∑ j, (gaussianEntropy (exposedLaws μ r x j)).toReal ≤
        (∑ r, ∫ y, g r y ∂(μ r)) / (m + 1) +
          a * ∑ i, Λ i * (gaussianEntropy (μ i)).toReal + η := by sorry

end MemOracleLB.Optimization.T33
