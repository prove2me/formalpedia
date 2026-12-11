-- Prove2me | Theorems.hex_47.hex_97.Thm_LL_ZetaWire1201_zeta_right_strip_ne_zero_55_4_fourteen
-- name    : LL_ZetaWire1201.zeta_right_strip_ne_zero_55_4_fourteen
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:38:43.959464+00:00
-- url     : https://prove2.me/theorems/4797b44d-c611-51ea-a07e-2e849fe4962c
-- title:
--   $\zeta(s)\ne0$ for $1/2<\Re s<1$, $55/4<\Im s\le14$
-- statement:
--   For every complex $\rho$ with $\tfrac12<\Re\rho<1$ and $55/4<\Im\rho\le 14$, $\zeta(\rho)\neq0$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft, Part I, Section 3.7.3.3, page 86; H. M. Edwards, Riemann's Zeta Function, Section 6.1

import Mathlib

open Complex
open scoped ComplexConjugate

namespace LL_ZetaWire1201
theorem zeta_right_strip_ne_zero_55_4_fourteen {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 55 / 4 < ρ.im) (ht : ρ.im ≤ 14) : riemannZeta ρ ≠ 0 := by sorry
end LL_ZetaWire1201
