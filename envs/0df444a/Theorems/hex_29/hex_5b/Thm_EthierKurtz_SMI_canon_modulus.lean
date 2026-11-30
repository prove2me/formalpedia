-- Prove2me | Theorems.hex_29.hex_5b.Thm_EthierKurtz_SMI_canon_modulus
-- name    : EthierKurtz.SMI.canon_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:39.353805+00:00
-- url     : https://prove2.me/theorems/295b6dd5-b7fe-4a9b-976b-4377f6607175
-- title:
--   Asymptotic equicontinuity of the partial-sum process of a mixing stationary sequence
-- statement:
--   Let $\mu$ satisfy `CanonHyp μ δ` and let $X_n(t)=(n+1)^{-1/2}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k$. For every horizon $T\ge0$ and all $\varepsilon,\eta>0$ there are $d>0$ and $N$ such that for all $n\ge N$
--
--   $$
--   \mu\Big(\exists\, s,t\in[0,T]:\ |s-t|\le d,\ |X_n(s)-X_n(t)|\ge\varepsilon\Big)\le\eta .
--   $$
--
--   This modulus-of-continuity estimate is the tightness half of the functional central limit theorem: together with finite-dimensional convergence it forces convergence of the paths to a continuous limit.
--
--   **Formalization Note** The probability is the outer measure of the displayed set, so no measurability of the event is required.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1, pp. 350–351 (tightness part of the conclusion)

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_modulus (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (T : ℝ≥0) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n, N ≤ n →
      μ {x | ∃ s ≤ T, ∃ t ≤ T, |(s : ℝ) - t| ≤ d ∧ ε ≤ |canonX n s x - canonX n t x|} ≤
        ENNReal.ofReal η := by sorry

end EthierKurtz.SMI
