-- Prove2me | Theorems.hex_32.hex_51.Thm_FoundationsML_MultiClass_calibration_function_basic_properties
-- name    : FoundationsML.MultiClass.calibration_function_basic_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:01:49.584779+00:00
-- url     : https://prove2.me/theorems/3251582f-02d1-5554-8dd5-15c4a0afd237
-- title:
--   Calibration function $\Delta H$: monotone, $\Delta H(0)=0$, and $v\,\Delta H(\Delta\ell/v)\le\Delta W$ (Zhang, Prop 23)
-- statement:
--   This is Proposition 23 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix A). It lists the basic properties of the calibration function $\Delta H$ that drive his surrogate-to-classification risk bounds (Theorem 24).
--
--   **Setting.** Let $Q$ be a set of conditional distributions and $F$ a set of predictions. For $q\in Q$ and $f\in F$, let $\Delta\ell(q,f)$ denote the excess true loss of the decision $T(f)$, and $\Delta W(q,f)$ the excess surrogate loss. Let $v:Q\to(0,\infty)$ be a weight function. Zhang's Definition 22 is
--   $$
--   \Delta H(\varepsilon)=\inf\Big(\Big\{\frac{\Delta W(q,f)}{v(q)}:\ \Delta\ell(q,f)\ge\varepsilon\,v(q)\Big\}\cup\{+\infty\}\Big),\qquad\varepsilon\ge0 .
--   $$
--
--   **Statement.**
--
--   1. $\Delta H\ge0$, and $\Delta H$ is non-decreasing.
--   2. For all $q$ and $f$,
--   $$v(q)\,\Delta H\Big(\frac{\Delta\ell(q,f)}{v(q)}\Big)\le\Delta W(q,f).$$
--   3. $\Delta H(0)=0$, provided $Q$ is nonempty, $\Delta\ell\ge0$, and $\inf_f\Delta W(q,f)=0$ for each $q$, i.e. for every $q$ and $\eta>0$ there is $f$ with $\Delta W(q,f)<\eta$.
--
--   Item 2 is the bridge to Theorem 24. Any convex $\zeta\le\Delta H$ satisfies $v\,\zeta(\Delta\ell/v)\le\Delta W$ pointwise, and Jensen's inequality integrates this to $\zeta(\mathbb E\,\Delta\ell)\le\mathbb E\,\Delta W$.
--
--   **Formalization Note.** $\Delta H$ takes values in $[0,\infty]$ (`ℝ≥0∞`). The ratio $\Delta W/v$ enters through `ENNReal.ofReal`, which clips negative values to $0$; in Zhang's setting $\Delta W\ge0$ anyway. The infimum over the empty set is $+\infty$, which matches the "$\cup\{+\infty\}$" in Definition 22. Item 1's nonnegativity is automatic in this type. Item 3's hypotheses make explicit what Zhang uses implicitly, namely that the excess losses are measured from their infima.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix A, Definition 22 and Proposition 23

import Mathlib

namespace FoundationsML.MultiClass

open scoped ENNReal

theorem calibration_function_basic_properties {Q F : Type*} (Dl DW : Q → F → ℝ) (v : Q → ℝ) (hv : ∀ q, 0 < v q) :
    let ΔH : ℝ → ℝ≥0∞ := fun ε =>
      ⨅ (q : Q) (f : F) (_ : ε * v q ≤ Dl q f), ENNReal.ofReal (DW q f / v q)
    Monotone ΔH ∧
    (∀ q f, ENNReal.ofReal (v q) * ΔH (Dl q f / v q) ≤ ENNReal.ofReal (DW q f)) ∧
    ((Nonempty Q ∧ (∀ q f, 0 ≤ Dl q f) ∧ ∀ q, ∀ η > 0, ∃ f, DW q f < η) → ΔH 0 = 0) := by sorry

end FoundationsML.MultiClass
