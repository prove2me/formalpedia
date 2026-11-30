-- Prove2me | Theorems.hex_23.hex_bf.Thm_FoundationsML_MultiClass_entropy_integral_polynomial_entropy_bound
-- name    : FoundationsML.MultiClass.entropy_integral_polynomial_entropy_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:19:41.194921+00:00
-- url     : https://prove2.me/theorems/23bff814-c939-58ef-bfc2-a1c0370c9993
-- title:
--   Entropy integral $n^{-1/2}\int_0^{\sqrt{2r}}H^{1/2}(\delta\sqrt\varepsilon u/2\sqrt r)\,du\le c\sqrt{r\varepsilon}$ under $H(u)\le Du^{-\alpha}$ (Koltchinskii–Panchenko (3.7))
-- statement:
--   This is the entropy-integral computation (3.7) in Koltchinskii and Panchenko's proof of Theorem 6.
--
--   Let $0<\alpha<2$ and $D>0$, and let $H:\mathbb R\to\mathbb R$ satisfy the polynomial entropy condition (3.1):
--   $$
--   H(u)\le D\,u^{-\alpha}\qquad(u>0).
--   $$
--   In the paper $H$ is the random metric entropy $H_{d_{P_n,2}}(\mathcal F;\cdot)$. Let $\delta,\varepsilon,r>0$ and $n\ge1$, and assume the sample-size condition (3.2) in the form
--   $$
--   \Big(\frac1{n\delta^\alpha}\Big)^{2/(2+\alpha)}\le\varepsilon .
--   $$
--   Then
--   $$
--   \frac1{\sqrt n}\int_0^{\sqrt{2r}}H^{1/2}\Big(\frac{\delta\sqrt\varepsilon\,u}{2\sqrt r}\Big)\,du\;\le\;\frac{2^{1/2+\alpha/4}\sqrt D}{1-\alpha/2}\,\sqrt{r\varepsilon}.
--   $$
--
--   In the proof, $r=r_N$ is the current variance level. The rescaling $u\mapsto\delta\sqrt\varepsilon u/(2\sqrt{r_N})$ comes from the Lipschitz constant $\frac2\delta\sqrt{r_N/\varepsilon}$ of the piecewise-linear cut-offs $\varphi_N$. The bound shows that the Dudley entropy integral for the class $\mathcal G_N=\{\varphi_N\circ f\}$ is of order $\sqrt{r_N\varepsilon}$, which is the estimate (3.8) on $\mathbb E_\varepsilon\hat R_n(\mathcal G_N)$ that drives the induction step.
--
--   **Formalization Note** The integral is the Lean interval integral over $[0,\sqrt{2r}]$. No measurability of $H$ is assumed; if the integrand is not integrable, the Lean integral is $0$ and the bound holds trivially. The constant $c$ of the paper is made explicit.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, Theorem 6 conditions (3.1) H(u) <= D u^{-alpha}, (3.2) eps >= (1/(n delta^alpha))^{2/(2+alpha)}, and proof of Theorem 6, p. 14, display (3.7): n^{-1/2} int_0^{(2r_N)^{1/2}} H^{1/2}(delta sqrt(eps) u / (2 sqrt(r_N))) du <= c sqrt(r_N eps)

import Mathlib

namespace FoundationsML.MultiClass

open Real
theorem entropy_integral_polynomial_entropy_bound (α D δ ε r : ℝ) (n : ℕ) (hα0 : 0 < α) (hα2 : α < 2) (hD : 0 < D)
    (hδ : 0 < δ) (hε : 0 < ε) (hr : 0 < r) (hn : 0 < n) (H : ℝ → ℝ)
    (hHD : ∀ u > 0, H u ≤ D * u ^ (-α))
    (hcond : (1 / ((n : ℝ) * δ ^ α)) ^ (2 / (2 + α)) ≤ ε) :
    (1 / Real.sqrt n) * ∫ u in (0 : ℝ)..Real.sqrt (2 * r),
        Real.sqrt (H (δ * Real.sqrt ε * u / (2 * Real.sqrt r))) ≤
      Real.sqrt D * 2 ^ (1 / 2 + α / 4) / (1 - α / 2) * Real.sqrt (r * ε) := by sorry

end FoundationsML.MultiClass
