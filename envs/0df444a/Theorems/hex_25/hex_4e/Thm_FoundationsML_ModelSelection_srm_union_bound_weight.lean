-- Prove2me | Theorems.hex_25.hex_4e.Thm_FoundationsML_ModelSelection_srm_union_bound_weight
-- name    : FoundationsML.ModelSelection.srm_union_bound_weight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:38:29.095911+00:00
-- url     : https://prove2.me/theorems/254e2a66-a98c-5d56-9ce8-ae62aa849f2e
-- title:
--   SRM union-bound weight: $e^{-2m(\varepsilon/2+\sqrt{\log k/m})^2}\le e^{-m\varepsilon^2/2}/k^2$
-- statement:
--   The weighting inequality behind the union bound in the proof of the structural risk minimization guarantee (Theorem 4.2).
--
--   Let $m\ge1$ be the sample size, $k\ge1$ an index of the hypothesis family, and $\varepsilon\ge0$. Then
--   $$\exp\!\Big(-2m\Big(\frac{\varepsilon}{2}+\sqrt{\frac{\log k}{m}}\Big)^{2}\Big)\;\le\;\frac{1}{k^{2}}\,\exp\!\Big(-\frac{m\varepsilon^{2}}{2}\Big).$$
--
--   In the proof of Theorem 4.2, the uniform deviation bound for $H_k$ is applied at accuracy $\varepsilon/2+\sqrt{\log k/m}$. The Hoeffding/McDiarmid tail $e^{-2m t^2}$ at that accuracy is at most $e^{-m\varepsilon^2/2}/k^2$. Summing over $k\ge1$ and using $\sum_k 1/k^2=\pi^2/6\le2$ gives the overall failure probability $2e^{-m\varepsilon^2/2}$ (Eq. 4.5).
--
--   **Formalization Note.** $\log$ is the natural logarithm `Real.log`, and $m,k$ are natural numbers cast to $\mathbb R$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.3, proof of Theorem 4.2, p. 67, chain of inequalities leading to Eq. (4.5)

import Mathlib

namespace FoundationsML.ModelSelection

/-- The per-index confidence weight in the proof of Theorem 4.2 (SRM; Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, p. 67): shifting the deviation by
`sqrt(log k / m)` turns the Hoeffding/McDiarmid tail into a summable `1/k^2` weight. -/
theorem srm_union_bound_weight (m : ℕ) (hm : 0 < m) (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 ≤ ε) :
    Real.exp (-(2 * (m : ℝ) * (ε / 2 + Real.sqrt (Real.log k / m)) ^ 2)) ≤
      Real.exp (-((m : ℝ) * ε ^ 2 / 2)) / (k : ℝ) ^ 2 := by sorry

end FoundationsML.ModelSelection
