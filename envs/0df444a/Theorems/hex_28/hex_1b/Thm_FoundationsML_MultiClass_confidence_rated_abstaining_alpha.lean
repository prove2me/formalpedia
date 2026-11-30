-- Prove2me | Theorems.hex_28.hex_1b.Thm_FoundationsML_MultiClass_confidence_rated_abstaining_alpha
-- name    : FoundationsML.MultiClass.confidence_rated_abstaining_alpha
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:16:50.574503+00:00
-- url     : https://prove2.me/theorems/281b9234-1945-472e-8be1-9873b9d83f59
-- title:
--   Abstaining weak hypotheses: optimal $\alpha$ gives $Z=W_0+2\sqrt{W_-W_+}$ (Schapire–Singer Eqs. (5)–(6))
-- statement:
--   This is the analytic treatment of abstaining weak hypotheses in Section 3.3 of Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3):297–336, 1999, p. 8, Eqs. (5)–(6). Chapter 9 of Mohri, Rostamizadeh and Talwalkar cites this paper for AdaBoost.MH.
--
--   **Setting.** A weak hypothesis with range $\{-1,0,+1\}$ may abstain by predicting $0$. With the current distribution $D$ and margins $u_i=y_ih(x_i)$, let
--   $$W_b=\sum_{i:\,u_i=b}D(i)\qquad(b\in\{-1,0,+1\}),$$
--   written $W_0$, $W_-$, $W_+$, with $W_0\ge0$ and $W_-,W_+>0$. The normalization factor as a function of the step size is
--   $$Z(\alpha)=W_0+W_-e^{\alpha}+W_+e^{-\alpha}.$$
--
--   **Statement.**
--
--   1. For every $\alpha\in\mathbb R$, $Z(\alpha)\ge W_0+2\sqrt{W_-W_+}$.
--   2. Eq. (5). The choice $\alpha=\tfrac12\ln(W_+/W_-)$ attains this value: $Z=W_0+2\sqrt{W_-W_+}$.
--   3. Eq. (6). Freund and Schapire's conservative choice
--   $$\alpha=\tfrac12\ln\frac{W_++\frac12W_0}{W_-+\frac12W_0}$$
--   gives
--   $$Z\le2\sqrt{\big(W_-+\tfrac12W_0\big)\big(W_++\tfrac12W_0\big)}.$$
--   4. Consequently,
--   $$W_0+2\sqrt{W_-W_+}\le2\sqrt{\big(W_-+\tfrac12W_0\big)\big(W_++\tfrac12W_0\big)}.$$
--   The exact minimization of Section 3.3 is never worse than the bound for the conservative choice.
--
--   When $W_0=0$ (no abstentions) the two choices coincide, and both give $2\sqrt{W_-W_+}$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 8, Section 3.3, Eqs. (5)-(6). Cited in Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., Section 9.6 (AdaBoost.MH)

import Mathlib

namespace FoundationsML.MultiClass

theorem confidence_rated_abstaining_alpha (W0 Wm Wp : ℝ) (h0 : 0 ≤ W0) (hm : 0 < Wm) (hp : 0 < Wp) :
    (∀ a : ℝ, W0 + 2 * Real.sqrt (Wm * Wp) ≤ W0 + Wm * Real.exp a + Wp * Real.exp (-a)) ∧
    W0 + Wm * Real.exp (1 / 2 * Real.log (Wp / Wm)) + Wp * Real.exp (-(1 / 2 * Real.log (Wp / Wm))) =
      W0 + 2 * Real.sqrt (Wm * Wp) ∧
    W0 + Wm * Real.exp (1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0))) +
        Wp * Real.exp (-(1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0)))) ≤
      2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) ∧
    W0 + 2 * Real.sqrt (Wm * Wp) ≤ 2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) := by sorry

end FoundationsML.MultiClass
