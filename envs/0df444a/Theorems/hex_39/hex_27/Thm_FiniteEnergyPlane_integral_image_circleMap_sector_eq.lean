-- Prove2me | Theorems.hex_39.hex_27.Thm_FiniteEnergyPlane_integral_image_circleMap_sector_eq
-- name    : FiniteEnergyPlane.integral_image_circleMap_sector_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-11T16:02:33.573391+00:00
-- url     : https://prove2.me/theorems/39275374-44f7-52b1-b4e1-431bd0695633
-- title:
--   Integration in polar coordinates over an annular sector of opening at most 2π
-- statement:
--   Let $E$ be a real normed space, $f:\mathbb{C}\to E$ any function, $0\le a$, $b\in\mathbb{R}$, and $\alpha,\beta\in\mathbb{R}$ with $\beta\le\alpha+2\pi$. Let $P(r,\theta)=re^{i\theta}$ and $S=(a,b)\times(\alpha,\beta)$. Then
--   $$\int_{P(S)} f(z)\,dz=\int_S r\,f(re^{i\theta})\,d(r,\theta),$$
--   with Lebesgue measure on $\mathbb{C}$ and on $\mathbb{R}^2$ (Bochner integrals; both sides are $0$ when $f$ is not integrable).
--
--   So integrals over an open annular sector $\{re^{i\theta}:a<r<b,\ \alpha<\theta<\beta\}$ whose angular opening is at most a full turn, in any angular position, may be computed in polar coordinates.
--
--   **Formalization Note.** $P(S)$ is the image of `Ioo a b ×ˢ Ioo α β` under `fun p : ℝ × ℝ => circleMap 0 p.1 p.2`, and the integrand on the right is `p.1 • f (circleMap 0 p.1 p.2)`.
-- source:
--   Toward H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), 159–226, proof of Theorem 2.1 (pp. 179–181)

import Mathlib

namespace FiniteEnergyPlane

open MeasureTheory Set
open scoped Real

/-- Integration in polar coordinates over an open annular sector `{r e^{iθ} : a < r < b, α < θ < β}` with
`0 ≤ a` and opening `β - α ≤ 2π`: the integral of `f` over the sector equals the integral of
`r • f (r e^{iθ})` over the parameter rectangle. -/
theorem integral_image_circleMap_sector_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) {a b α β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ α + 2 * π) :
    ∫ z in (fun p : ℝ × ℝ => circleMap 0 p.1 p.2) '' (Ioo a b ×ˢ Ioo α β), f z =
      ∫ p in Ioo a b ×ˢ Ioo α β, p.1 • f (circleMap 0 p.1 p.2) := by
  sorry

end FiniteEnergyPlane
