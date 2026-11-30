-- Prove2me | Theorems.hex_37.hex_23.Thm_EthierKurtz_SMI_canon_tail
-- name    : EthierKurtz.SMI.canon_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:30:45.157921+00:00
-- url     : https://prove2.me/theorems/3723ed07-f616-5ea9-ad09-0acdbd01fe54
-- title:
--   Uniform tail control of the partial-sum process of a mixing stationary sequence
-- statement:
--   Let $\mu$ satisfy `CanonHyp μ δ` and let $X_n(t)=(n+1)^{-1/2}\sum_{k=1}^{\lfloor (n+1)t\rfloor}x_k$. For all $\varepsilon,\eta>0$ there are $T\ge0$ and $N$ such that for every $n\ge N$
--
--   $$
--   \mu\Big(\exists\, t\ge T:\ |X_n(t)|\ge\varepsilon(1+t)^2\Big)\le\eta .
--   $$
--
--   The estimate controls the paths uniformly at large times; it is used to compactify the time axis $[0,\infty)$ into $[0,1]$ when deducing convergence uniformly on every compact interval from convergence on $[0,1]$.
-- source:
--   Ethier & Kurtz, Markov Processes (Wiley 1986), Ch. 7, Sec. 3, Theorem 3.1, pp. 350–351 (auxiliary estimate for convergence on the whole half-line)

import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI

theorem canon_tail (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      μ {x | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |canonX n t x|} ≤ ENNReal.ofReal η := by sorry

end EthierKurtz.SMI
