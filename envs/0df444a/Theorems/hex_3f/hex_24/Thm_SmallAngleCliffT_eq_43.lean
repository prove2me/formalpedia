-- Prove2me | Theorems.hex_3f.hex_24.Thm_SmallAngleCliffT_eq_43
-- name    : SmallAngleCliffT.eq_43
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:58:44.455797+00:00
-- url     : https://prove2.me/theorems/3f248034-89bf-5a1b-b55e-215da96ca48b
-- title:
--   Eq. (43): for $0<\theta<\varphi<\pi/4$, $\lambda=p+c_I-2c_X-c_Z=\tan\alpha\sin2\theta+\cos2\theta$, $\tan\alpha=(1-x^2)/(xy)$, and $c_Z<0$
-- statement:
--   Let $0<\theta<\varphi<\pi/4$ and $0<r\le1$, and let $p,c_I,c_X,c_Z$ be the small-angle coefficients of Eqs. (36)–(40) for an over-rotation with top-left entry $re^{i\varphi}$ and the identity as under-rotation; put $x=r\cos\varphi$, $y=r\sin\varphi$ and $\tan\alpha:=\dfrac{2/r^2-1-\cos2\varphi}{\sin2\varphi}$. Then
--
--   1. (Eqs. (41)–(42)) $\lambda=|p|+|c_I|+2|c_X|+|c_Z|=p+c_I-2c_X-c_Z$;
--   2. (Eq. (43)) $\lambda=\tan\alpha\,\sin2\theta+\cos2\theta$;
--   3. (Eq. (44)) $\tan\alpha=\dfrac{1-x^2}{xy}$;
--   4. (footnote 6) $c_Z=\sin^2\theta-\sin^2\varphi\,\dfrac{\sin2\theta}{\sin2\varphi}=\sin^2\theta\Bigl(1-\dfrac{\tan\varphi}{\tan\theta}\Bigr)<0$.
--
--   This is the closed form of the sampling overhead of the small-angle quasi-probability method.
--
--   Differences from the source:
--   - encoding: tan α, the tangent of an angle α → the real number (2/r² − 1 − cos 2φ)/sin 2φ; reason: (44) defines tan α by this expression and α itself is never used
--   - encoding: coefficients of an over-rotation U ∈ SU(2) with u = r e^{iφ} → functions of real parameters r, φ with 0 < r ≤ 1; reason: Eqs. (36)-(44) depend on U only through (r, φ); r = |u| ≤ 1 for SU(2), and r > 0 only excludes r = 0, where p = sin 2θ/(r² sin 2φ) is undefined
-- source:
--   Bothe, Sünderhauf, Witham, Campbell, Blunt, arXiv:2605.31544v2, Eq. (43) (Section V), p. 12

import Mathlib
import Definitions.hex_48.hex_a3.Def_SmallAngleCliffT_Coefficients

set_option autoImplicit false

namespace SmallAngleCliffT

/-- Eqs. (41)–(44) and footnote 6 (arXiv:2605.31544v2, Section V, p. 12). For
`0 < θ < φ < π/4` and `0 < r ≤ 1`, with `p, c_I, c_X, c_Z` of Eqs. (36)–(40), `x = r cos φ`,
`y = r sin φ`:
* (42) the coefficients have definite signs, so `λ = |p| + |c_I| + 2|c_X| + |c_Z| = p + c_I − 2c_X − c_Z`;
* (43) `λ = tan α · sin 2θ + cos 2θ`, with `tan α := (2/r² − 1 − cos 2φ)/sin 2φ`;
* (44) `tan α = (1 − x²)/(xy)`;
* footnote 6: `c_Z = sin²θ − sin²φ sin 2θ / sin 2φ = sin²θ (1 − tan φ / tan θ) < 0`. -/
theorem eq_43 (θ φ r : ℝ) (hθ : 0 < θ) (hθφ : θ < φ) (hφ : φ < Real.pi / 4)
    (hr : 0 < r) (hr1 : r ≤ 1) :
    lam θ r φ = quasiP θ r φ + cI θ r φ - 2 * cX θ r φ - cZ θ r φ ∧
    lam θ r φ = tanAlpha r φ * Real.sin (2 * θ) + Real.cos (2 * θ) ∧
    tanAlpha r φ = (1 - (r * Real.cos φ) ^ 2) / ((r * Real.cos φ) * (r * Real.sin φ)) ∧
    cZ θ r φ = Real.sin θ ^ 2 - Real.sin φ ^ 2 * Real.sin (2 * θ) / Real.sin (2 * φ) ∧
    cZ θ r φ = Real.sin θ ^ 2 * (1 - Real.tan φ / Real.tan θ) ∧
    cZ θ r φ < 0 := by sorry

end SmallAngleCliffT
