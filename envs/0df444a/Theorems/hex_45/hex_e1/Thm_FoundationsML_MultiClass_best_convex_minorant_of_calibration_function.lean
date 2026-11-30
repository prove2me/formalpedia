-- Prove2me | Theorems.hex_45.hex_e1.Thm_FoundationsML_MultiClass_best_convex_minorant_of_calibration_function
-- name    : FoundationsML.MultiClass.best_convex_minorant_of_calibration_function
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:05:02.223807+00:00
-- url     : https://prove2.me/theorems/45e1a44e-3aeb-5e1d-9a4b-4beec424b087
-- title:
--   Best nondecreasing convex minorant $\zeta^*$ of $\Delta H$: $\zeta^*\le\Delta H$, monotone, maximal, and positive (Zhang, Prop 25)
-- statement:
--   This is Proposition 25 of Zhang (*Statistical analysis of some multi-category large margin classification methods*, JMLR 5, 2004, Appendix A), which goes back to Bartlett, Jordan and McAuliffe (2003). It constructs the best convex nondecreasing minorant $\zeta^\ast$ of a calibration function $H=\Delta H$ (Zhang's Definition 22). This is the function that, fed into Theorem 24, gives the sharpest surrogate regret bound obtainable by that method.
--
--   **Setting.** Let $H:\mathbb R\to[-\infty,+\infty]$ be nondecreasing and nonnegative on $[0,\infty)$; by Proposition 23, $\Delta H$ has these properties. Define
--   $$
--   \zeta^\ast(\varepsilon)=\sup\Big\{a\varepsilon+b:\ a\ge0,\ b\in\mathbb R,\ az+b\le H(z)\ \text{for all }z\ge0\Big\},
--   $$
--   the supremum of all nondecreasing affine minorants of $H$ on $[0,\infty)$.
--
--   **Statement.**
--
--   1. $\zeta^\ast(\varepsilon)\le H(\varepsilon)$ for every $\varepsilon\ge0$.
--   2. $\zeta^\ast$ is nondecreasing.
--   3. Every function $\zeta$ that is convex on $[0,\infty)$ with $\zeta\le H$ there satisfies $\zeta(\varepsilon)\le\zeta^\ast(\varepsilon)$ for all $\varepsilon\ge0$.
--   4. Assume $H$ admits an affine minorant $az+b\le H(z)$ ($z\ge0$) with slope $a>0$, and $H(\varepsilon)>0$ for every $\varepsilon>0$. Then $\zeta^\ast(\varepsilon)>0$ for every $\varepsilon>0$.
--
--   Item 4 is the hinge of Corollary 26. A positive calibration function, which ISC guarantees by Lemma 28, yields a convex minorant that is still positive away from $0$. Inverting that minorant shows that driving the excess surrogate risk to zero drives the excess classification risk to zero.
--
--   **Formalization Note.** Values lie in the extended reals (`EReal`), so $H=+\infty$ is allowed, as in Definition 22. Zhang's proof of item 3 takes a supporting line of $\zeta$, which may have negative slope. In that case the formal proof uses instead the constant line at height $\zeta(\varepsilon)$, which is admissible because $H$ is nondecreasing. Monotonicity of $H$ is therefore an explicit hypothesis. Convexity of $\zeta^\ast$, a pointwise supremum of affine functions, is not restated.
-- source:
--   Zhang, Statistical Analysis of Some Multi-Category Large Margin Classification Methods, JMLR 5 (2004) 1225-1251, https://www.jmlr.org/papers/volume5/zhang04b/zhang04b.pdf, Appendix A, Proposition 25 (after Bartlett-Jordan-McAuliffe 2003); uses monotonicity of Delta H from Proposition 23

import Mathlib

namespace FoundationsML.MultiClass

theorem best_convex_minorant_of_calibration_function (H : ℝ → EReal) (hHmono : MonotoneOn H (Set.Ici 0))
    (hH0 : ∀ z, 0 ≤ z → (0 : EReal) ≤ H z) :
    let ζs : ℝ → EReal := fun ε => sSup {y : EReal | ∃ a b : ℝ, 0 ≤ a ∧
      (∀ z, 0 ≤ z → ((a * z + b : ℝ) : EReal) ≤ H z) ∧ y = ((a * ε + b : ℝ) : EReal)}
    (∀ ε, 0 ≤ ε → ζs ε ≤ H ε) ∧ Monotone ζs ∧
    (∀ ζ : ℝ → ℝ, ConvexOn ℝ (Set.Ici 0) ζ → (∀ z, 0 ≤ z → ((ζ z : ℝ) : EReal) ≤ H z) →
      ∀ ε, 0 ≤ ε → ((ζ ε : ℝ) : EReal) ≤ ζs ε) ∧
    ((∃ a b : ℝ, 0 < a ∧ ∀ z, 0 ≤ z → ((a * z + b : ℝ) : EReal) ≤ H z) →
      (∀ z, 0 < z → (0 : EReal) < H z) → ∀ ε, 0 < ε → (0 : EReal) < ζs ε) := by sorry

end FoundationsML.MultiClass
