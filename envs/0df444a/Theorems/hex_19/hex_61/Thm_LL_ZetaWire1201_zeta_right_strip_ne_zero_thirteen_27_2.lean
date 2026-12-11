-- Prove2me | Theorems.hex_19.hex_61.Thm_LL_ZetaWire1201_zeta_right_strip_ne_zero_thirteen_27_2
-- name    : LL_ZetaWire1201.zeta_right_strip_ne_zero_thirteen_27_2
-- status  : Proved
-- author  : @sthubbar
-- created : 2026-12-01T12:38:23.32476+00:00
-- url     : https://prove2.me/theorems/19614b47-d836-55df-903b-73a71178affa
-- title:
--   $\zeta(s)\ne0$ for $1/2<\Re s<1$, $13<\Im s\le27/2$
-- statement:
--   For every complex $\rho$ with $\tfrac12<\Re\rho<1$ and $13<\Im\rho\le 27/2$, $\zeta(\rho)\neq0$.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, book draft, Part I, Section 3.7.3.3, page 86; H. M. Edwards, Riemann's Zeta Function, Section 6.1

import Mathlib

open Complex
open scoped ComplexConjugate

namespace LL_ZetaWire1201
theorem zeta_right_strip_ne_zero_thirteen_27_2 {ρ : ℂ} (h0 : 1 / 2 < ρ.re) (h1 : ρ.re < 1)
    (ht0 : 13 < ρ.im) (ht : ρ.im ≤ 27 / 2) : riemannZeta ρ ≠ 0 := by sorry
end LL_ZetaWire1201
