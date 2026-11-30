-- Prove2me | Theorems.hex_23.hex_3f.Thm_QuantumOnePCA369_PauliPCA_lepskii_radius_bound
-- name    : QuantumOnePCA369.PauliPCA.lepskii_radius_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:01:40.225909+00:00
-- url     : https://prove2.me/theorems/233f77cb-54d9-5fc8-85fa-bf8da790d5c6
-- title:
--   Choice of $\mu_i$: Bernstein deviation plus bias $\le4\sqrt{\beta_i^2L/M}$ (proof of Lemma 3.2)
-- statement:
--   Let $M>0$, $L>0$ and $0\le\beta^2\le\beta_i^2$ with $\beta_i^2>0$, and set $\mu_i=\sqrt{M\beta_i^2/L}$. Then
--
--   $$\frac{4\mu_iL}{3M}+\sqrt{\frac{2\beta^2L}{M}}+\frac{\beta^2}{\mu_i}\ \le\ 4\sqrt{\frac{\beta_i^2L}{M}} .$$
--
--   In the proof of Lemma 3.2, $L=\log(4dI/\delta)$, and the left-hand side is the matrix Bernstein deviation plus the clipping bias of the estimator $\hat X_i$. The inequality says that the threshold $\mu_i$ of Algorithm 1 makes every estimator with $\beta_i\ge\beta$ accurate to within $4\sqrt{\beta_i^2L/M}$, which is the accuracy radius used by Lepskii's selection rule.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 3.2 (p. 8): "$\|\hat X_i-\mathbb EX_{i,m}\|_\infty\le\frac{4\mu_i\log(4dI/\delta)}{3M}+\sqrt{\frac{2\beta^2\log(4dI/\delta)}{M}}+\frac{\beta^2}{\mu_i}$. Conditioned on the success of this event, the definition of $\mu_i$ implies that for every $\beta_i\ge\beta$, $\|\hat X_i-\mathbb EX_{i,m}\|_\infty\le4\sqrt{\beta_i^2\log(4dI/\delta)/M}$." Algorithm 1, line 5: $\mu_i=\sqrt{M\beta_i^2/\log(4dI/\delta)}$.

import Mathlib

open Real

namespace QuantumOnePCA369.PauliPCA

theorem lepskii_radius_bound :
    ∀ M L b2 bi2 : ℝ, 0 < M → 0 < L → 0 ≤ b2 → b2 ≤ bi2 → 0 < bi2 → 4 * Real.sqrt (M * bi2 / L) * L / (3 * M) + Real.sqrt (2 * b2 * L / M) + b2 / Real.sqrt (M * bi2 / L) ≤ 4 * Real.sqrt (bi2 * L / M) := by sorry

end QuantumOnePCA369.PauliPCA
