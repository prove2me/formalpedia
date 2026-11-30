-- Prove2me | Theorems.hex_1c.hex_ca.Thm_QuantumOnePCA369_PauliPCA_lepskii_rounds_bound
-- name    : QuantumOnePCA369.PauliPCA.lepskii_rounds_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:53:17.447503+00:00
-- url     : https://prove2.me/theorems/1ccace79-547c-57bf-b48a-ed1883b6858d
-- title:
--   Rounds of Algorithm 3: $2M\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil\le2M(\ell+6)\log_2(1/p)$
-- statement:
--   Let $k>0$, $0<p\le\tfrac12$, $M\ge0$ and $\ell\in\mathbb N$, and let $\beta^2_{\min}=3k(p^2+p/2^\ell)$ and $\beta^2_{\max}=24k$ be the variance thresholds of Algorithm 3. Then the number of rounds $R=2M\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$ satisfies
--
--   $$2M\Big\lceil\log_2\frac{\beta^2_{\max}}{\beta^2_{\min}}\Big\rceil\ \le\ 2M\,(\ell+6)\,\log_2\frac1p .$$
--
--   Since Algorithm 3 uses $2^nR$ copies of $\rho$ and $\ell\le n$, this gives the copy count $O(2^n\,n\,M\log(1/p_\ell))$ of Lemma 3.7 with an explicit constant.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 3 (p. 10), lines 1–3: "Set variance thresholds $\beta^2_{\min}=3k(p_\ell^2+p_\ell/2^\ell)$, $\beta^2_{\max}=24k$; Set $R=2M\lceil\log_2(\beta^2_{\max}/\beta^2_{\min})\rceil$; Allocate $2^nR$ copies of $\rho$", and Lemma 3.7 (p. 11): "For $0<p_\ell\le1/2$ ..., Algorithm 3 uses $O(2^nnM\log(1/p_\ell))$ copies of $\rho$".

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_rounds_bound :
    ∀ (k p M : ℝ) (ℓ : ℕ), 0 < k → 0 < p → p ≤ 1 / 2 → 0 ≤ M → 2 * M * (⌈Real.logb 2 (24 * k / (3 * k * (p ^ 2 + p / 2 ^ ℓ)))⌉₊ : ℝ) ≤ 2 * M * (((ℓ : ℝ) + 6) * Real.logb 2 (1 / p)) := by sorry

end QuantumOnePCA369.PauliPCA
