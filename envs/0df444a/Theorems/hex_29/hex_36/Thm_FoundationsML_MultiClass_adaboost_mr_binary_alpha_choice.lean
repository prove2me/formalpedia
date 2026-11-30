-- Prove2me | Theorems.hex_29.hex_36.Thm_FoundationsML_MultiClass_adaboost_mr_binary_alpha_choice
-- name    : FoundationsML.MultiClass.adaboost_mr_binary_alpha_choice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:48:41.027713+00:00
-- url     : https://prove2.me/theorems/2936a955-55d3-4046-8afa-1ccf19e9fa87
-- title:
--   AdaBoost.MR with $\pm1$ hypotheses: $\alpha^*=\frac12\ln(W_-/W_+)$ gives $Z=W_0+2\sqrt{W_-W_+}$ (corrected Eqs. (22)–(24))
-- statement:
--   This is the exact step-size computation for AdaBoost.MR with weak hypotheses of range $\{-1,+1\}$, from Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 22, Eqs. (22)–(24). The sign of the logarithm is corrected to match the definition (23) of $W_b$; see the companion theorem `adaboost_mr_binary_alpha_printed` for the printed sign.
--
--   **Setting.**
--
--   - $D(i,\ell_0,\ell_1)$ is a nonnegative weight on triples (example $i$, labels $\ell_0,\ell_1\in\{1,\dots,k\}$).
--   - The weak hypothesis has values $h(x_i,\ell)\in\{-1,+1\}$, so $\tfrac12(h(x_i,\ell_0)-h(x_i,\ell_1))\in\{-1,0,+1\}$.
--   - The round's normalization factor in AdaBoost.MR (Figure 4) is
--   $$Z(\alpha)=\sum_{i,\ell_0,\ell_1}D(i,\ell_0,\ell_1)\exp\big(\tfrac12\alpha(h(x_i,\ell_0)-h(x_i,\ell_1))\big).$$
--   - As in Eq. (23), for $b\in\{-1,0,+1\}$ let
--   $$W_b=\sum_{i,\ell_0,\ell_1}D(i,\ell_0,\ell_1)\,[\![h(x_i,\ell_0)-h(x_i,\ell_1)=2b]\!].$$
--   Assume $W_{+1}>0$ and $W_{-1}>0$.
--
--   **Statement.**
--
--   1. $Z(\alpha)=W_0+W_{+1}e^{\alpha}+W_{-1}e^{-\alpha}$ for every real $\alpha$.
--   2. The choice
--   $$\alpha^*=\tfrac12\ln\frac{W_{-1}}{W_{+1}}$$
--   gives Eq. (24):
--   $$Z(\alpha^*)=W_0+2\sqrt{W_{-1}W_{+1}}.$$
--   3. $\alpha^*$ minimizes $Z$: $Z(\alpha^*)\le Z(\alpha)$ for all $\alpha$.
--
--   With $W_b$ defined as in (23), the weight $W_{+1}$ collects the misordered pairs. These are the pairs whose weight the update multiplies by $e^{\alpha}$. Hence the optimal step is $\tfrac12\ln(W_{-1}/W_{+1})$, the reciprocal of the ratio printed in Eq. (22). Equivalently, Eq. (22) is correct if (23) uses $h(x_i,\ell_1)-h(x_i,\ell_0)=2b$, which matches the convention $u_i=y_ih(x_i)$ of Section 3.3.
--
--   **Formalization Note.** The statement does not need $D$ to be supported on crucial pairs or to sum to one; it holds for any nonnegative weights.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 22, Section 9, Eqs. (22)-(24) (with Figure 4 update and Section 3.3); sign of Eq. (22) corrected to match Eq. (23)

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem adaboost_mr_binary_alpha_choice (m k : ℕ) (D : Fin m → Fin k → Fin k → ℝ) (h : Fin m → Fin k → ℝ)
    (hh : ∀ i l, h i l = 1 ∨ h i l = -1)
    (W : ℝ → ℝ)
    (hW : ∀ b, W b = ∑ i, ∑ l0, ∑ l1, if h i l0 - h i l1 = 2 * b then D i l0 l1 else 0)
    (hWp : 0 < W 1) (hWm : 0 < W (-1)) :
    (∀ α : ℝ, ∑ i, ∑ l0, ∑ l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) =
      W 0 + W 1 * Real.exp α + W (-1) * Real.exp (-α)) ∧
    ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W (-1) / W 1)) * (h i l0 - h i l1)) =
      W 0 + 2 * Real.sqrt (W (-1) * W 1) ∧
    ∀ α : ℝ, ∑ i, ∑ l0, ∑ l1, D i l0 l1 *
        Real.exp (1 / 2 * (1 / 2 * Real.log (W (-1) / W 1)) * (h i l0 - h i l1)) ≤
      ∑ i, ∑ l0, ∑ l1, D i l0 l1 * Real.exp (1 / 2 * α * (h i l0 - h i l1)) := by sorry

end FoundationsML.MultiClass
