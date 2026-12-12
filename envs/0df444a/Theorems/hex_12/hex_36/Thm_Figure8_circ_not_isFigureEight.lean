-- Prove2me | Theorems.hex_12.hex_36.Thm_Figure8_circ_not_isFigureEight
-- name    : Figure8.circ_not_isFigureEight
-- status  : Proved
-- author  : @xuanji
-- created : 2026-12-11T22:47:43.951059+00:00
-- url     : https://prove2.me/theorems/123652aa-9ce3-5675-915c-8505f3f034d7
-- title:
--   A circle is not a figure-eight (sanity check)
-- statement:
--   **Sanity check.** For $r > 0$ and any $\omega$, $T$, uniform circular motion $t \mapsto r e^{i\omega t}$ is not a three-body figure-eight: `IsFigureEight 3 (circ r ω) T` fails, since a figure-eight passes through the origin at $t = 0$ while the circle stays at distance $r$ from it.
-- source:
--   Lagrange (1772) equilateral relative equilibrium; see e.g. Chenciner-Montgomery 2000, Section 1

import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8

open ComplexConjugate

namespace Figure8

/-- **The circle is not a figure-eight (sanity check).** -/
theorem circ_not_isFigureEight (r ω T : ℝ) (hr : 0 < r) : ¬ IsFigureEight 3 (circ r ω) T := by sorry

end Figure8
