-- Prove2me | Theorems.hex_3d.hex_ac.Thm_FoundationsML_MultiClass_low_noise_calibration_pointwise_rate
-- name    : FoundationsML.MultiClass.low_noise_calibration_pointwise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:54:38.552618+00:00
-- url     : https://prove2.me/theorems/3daccc2c-dc23-5a13-8e10-e635dd839104
-- title:
--   Low-noise calibration: $\Delta W/v\ge\varepsilon^{(\alpha+2)/(\alpha+1)}c_\gamma^{-1/(\alpha+1)}c_\varphi^{-2}$ with $v=\gamma^{-\alpha}/c_\gamma$ (Zhang, Thm 13 proof)
-- statement:
--   This is the pointwise calibration estimate in the proof of Theorem 13 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Section 4.3). It refines the one-versus-all surrogate regret bound under Tsybakov's low-noise condition.
--
--   **Setting.** For a conditional probability vector $q$, let $\gamma=\gamma(q)>0$ be the gap between the largest and second-largest class probabilities. Let $\alpha\ge0$, and let $c_\gamma=\mathbb E_X\gamma(X)^{-\alpha}$ be the normalizing constant, so that the weight
--   $$
--   v(q)=\frac{\gamma(q)^{-\alpha}}{c_\gamma}
--   $$
--   satisfies $\mathbb E_Xv=1$. Let $d=q_2-q_1$ be the excess conditional classification error of a prediction. When $d>0$ it is at least the gap: $d\ge\gamma$. The proof of Theorem 11 gives $\Delta W\ge c_\varphi^{-2}d^2$ for the excess surrogate risk $\Delta W$.
--
--   **Statement.** Let $\alpha\ge0$, $c_\gamma,c_\varphi>0$, $0<\gamma\le d$, $\varepsilon\ge0$, and suppose
--   $$
--   \Delta W\ge\frac{d^2}{c_\varphi^2}\qquad\text{and}\qquad d\ge\varepsilon\,\frac{\gamma^{-\alpha}}{c_\gamma}.
--   $$
--   Then
--   $$
--   \frac{\Delta W}{\gamma^{-\alpha}/c_\gamma}\ \ge\ \varepsilon^{\frac{\alpha+2}{\alpha+1}}\,c_\gamma^{-\frac1{\alpha+1}}\,c_\varphi^{-2}.
--   $$
--
--   In Zhang's notation, this says $c_\gamma^{1/(\alpha+1)}c_\varphi^2\,\Delta H_{\ell,W,T,v}(\varepsilon)\ge\varepsilon^{(\alpha+2)/(\alpha+1)}$. Feeding the convex minorant $\zeta(\varepsilon)=c_\gamma^{-1/(\alpha+1)}c_\varphi^{-2}\varepsilon^{(\alpha+2)/(\alpha+1)}$ into Theorem 24 gives the low-noise rate
--   $$
--   \ell(T(f))-\ell_B\le c_\varphi^{\frac{2\alpha+2}{\alpha+2}}\,c_\gamma^{\frac1{\alpha+2}}\big(\text{excess surrogate risk}\big)^{\frac{\alpha+1}{\alpha+2}}.
--   $$
--   This interpolates between the square-root rate ($\alpha=0$) and the linear rate ($\alpha\to\infty$).
--
--   **Formalization Note.** Powers with real exponents are `Real.rpow`. The quantities $d$, $\gamma$ and $\Delta W$ are real parameters, and the two displayed hypotheses are the facts established in Zhang's proof before this step.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Section 4.3, Theorem 13 and its proof (pp. 1237-1238), building on the proof of Theorem 11

import Mathlib

namespace FoundationsML.MultiClass

open Real

theorem low_noise_calibration_pointwise_rate (α cγ cφ γ d ε ΔW : ℝ) (hα : 0 ≤ α) (hcγ : 0 < cγ) (hcφ : 0 < cφ)
    (hγ : 0 < γ) (hγd : γ ≤ d) (hε : 0 ≤ ε) (hW : d ^ 2 / cφ ^ 2 ≤ ΔW)
    (h : ε * (γ ^ (-α) / cγ) ≤ d) :
    ε ^ ((α + 2) / (α + 1)) * cγ ^ (-(1 / (α + 1))) / cφ ^ 2 ≤ ΔW / (γ ^ (-α) / cγ) := by sorry

end FoundationsML.MultiClass
