-- Prove2me | Theorems.hex_46.hex_a4.Thm_FoundationsML_MultiClass_weighted_jensen_surrogate_regret_transfer
-- name    : FoundationsML.MultiClass.weighted_jensen_surrogate_regret_transfer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:48:40.05374+00:00
-- url     : https://prove2.me/theorems/46a44566-3880-4a0e-ad72-3f0ecd6a3bd4
-- title:
--   Calibration to risk: $\zeta(\mathbb E\,\Delta\ell)\le\mathbb E\,\Delta W$ for convex $\zeta\le\Delta H$ with weights $v$ (Zhang, Thm 24)
-- statement:
--   This is Theorem 24 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix A), the general device that turns a pointwise calibration inequality into a bound on the expected excess classification loss. It underlies Zhang's quantitative results (Theorems 11 and 13) and follows Bartlett, Jordan and McAuliffe and Zhang (2004) for the binary case.
--
--   **Setting.** Let $(\mathcal X,\mu)$ be a probability space. For each $x$, let $e(x)=\Delta\ell(q(x),T(f(x)))\ge0$ be the conditional excess true loss of a predictor $f$, and $D(x)=\Delta W(q(x),f(x))$ its conditional excess surrogate loss. Let $v:\mathcal X\to(0,\infty)$ be a weight function with $\mathbb E_\mu v=1$. Zhang's Definition 22 sets
--   $$
--   \Delta H(\varepsilon)=\inf\Big\{\tfrac{\Delta W(q,f)}{v(q)}:\Delta\ell(q,T(f))\ge\varepsilon v(q)\Big\}.
--   $$
--   Proposition 23 shows $v\,\Delta H(\Delta\ell/v)\le\Delta W$. Hence, for any $\zeta\le\Delta H$, the pointwise inequality
--   $$
--   v(x)\,\zeta\Big(\frac{e(x)}{v(x)}\Big)\le D(x)\qquad\text{for all }x \tag{$\ast$}
--   $$
--   holds.
--
--   **Statement.** Let $\zeta:\mathbb R\to\mathbb R$ be convex on $[0,\infty)$ and assume $(\ast)$. Assume that $e$, $v$, $D$ and $x\mapsto v(x)\zeta(e(x)/v(x))$ are $\mu$-integrable. Then
--   $$
--   \zeta\big(\mathbb E_\mu e\big)\le\mathbb E_\mu D .
--   $$
--
--   In words, the expected excess surrogate risk controls the excess classification risk through any convex minorant of the calibration function $\Delta H$. With $v\equiv1$ this gives distribution-free surrogate regret bounds. Non-constant weights $v$ give the sharper low-noise bounds of Zhang's Theorem 13.
--
--   **Formalization Note.** The hypothesis $\zeta\le\Delta H$, together with Proposition 23, is packaged as the pointwise inequality $(\ast)$, and the functions $e$, $D$ and $v$ are given directly on $\mathcal X$. No continuity of $\zeta$ is assumed: the proof uses a supporting line rather than Mathlib's Jensen inequality.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix A, Definition 22, Proposition 23 (last item) and Theorem 24

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory

theorem weighted_jensen_surrogate_regret_transfer {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (e v D : X → ℝ) (ζ : ℝ → ℝ)
    (he0 : ∀ x, 0 ≤ e x) (hv : ∀ x, 0 < v x) (hv1 : ∫ x, v x ∂μ = 1)
    (hei : Integrable e μ) (hvi : Integrable v μ) (hDi : Integrable D μ)
    (hζi : Integrable (fun x => v x * ζ (e x / v x)) μ)
    (hconv : ConvexOn ℝ (Set.Ici 0) ζ)
    (hpt : ∀ x, v x * ζ (e x / v x) ≤ D x) :
    ζ (∫ x, e x ∂μ) ≤ ∫ x, D x ∂μ := by sorry

end FoundationsML.MultiClass
