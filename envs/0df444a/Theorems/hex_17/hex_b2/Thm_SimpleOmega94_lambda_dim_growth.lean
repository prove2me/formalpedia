-- Prove2me | Theorems.hex_17.hex_b2.Thm_SimpleOmega94_lambda_dim_growth
-- name    : SimpleOmega94.lambda_dim_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-14T09:35:18.316454+00:00
-- url     : https://prove2.me/theorems/17b20b8d-0456-5630-b2a5-76a1742f2870
-- title:
--   Dimension growth of the graded exterior algebra $\Lambda$ and $\Lambda^{\otimes r}$
-- statement:
--   Let $\Lambda = \bigoplus_{m \ge 0} V_{m/2}$ be the graded exterior algebra on generators $\psi_0, \psi_1, \dots$ of half-integer degrees $\deg(\psi_i) = i + \frac{1}{2}$, so a basis of $V_{m/2}$ consists of strict partitions $I \subset \mathbb{Z}_{\ge 0}$ with $\sum_{i \in I}(2i+1) = m$, and a basis of the graded piece $V_{m/2}^{(r)} \subset \Lambda^{\otimes r}$ consists of $r$-tuples of strict partitions of total doubled energy $m$. With $c_0 := \pi / \sqrt{3}$:
--
--   1. $\ln \dim V_{m/2} \le c_0 \sqrt{m/2}$ for all $m \ge 0$.
--   2. $\ln \dim V_{m/2}^{(r)} \le c_0 \sqrt{r \cdot m/2}$ for all $r, m \ge 0$.
--   3. For every $\varepsilon > 0$, for all sufficiently large $M$ there exists $m \le M$ such that $(c_0 - \varepsilon)\sqrt{M/2} \le \ln \dim V_{m/2}$.
-- source:
--   Self-contained proof of omega = 9/4 (omega_94_simple_proof.tex), Section 3.2, Lemma 3.3 (eq. 3.2)

import Definitions.hex_0c.hex_9c.Def_SimpleOmega94_CauchyPairing

set_option autoImplicit false

namespace SimpleOmega94

theorem lambda_dim_growth :
    (∀ m : ℕ, Real.log (strictPartDim m : ℝ) ≤ lambdaConst * Real.sqrt ((m : ℝ) / 2)) ∧
    (∀ r m : ℕ, Real.log (strictPartPowDim r m : ℝ) ≤
      lambdaConst * Real.sqrt ((r : ℝ) * ((m : ℝ) / 2))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ m : ℕ, m ≤ M ∧
        (lambdaConst - ε) * Real.sqrt ((M : ℝ) / 2) ≤ Real.log (strictPartDim m : ℝ)) := by
  sorry

end SimpleOmega94
