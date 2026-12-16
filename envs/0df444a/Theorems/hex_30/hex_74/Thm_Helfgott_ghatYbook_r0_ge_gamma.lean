-- Prove2me | Theorems.hex_30.hex_74.Thm_Helfgott_ghatYbook_r0_ge_gamma
-- name    : Helfgott.ghatYbook_r0_ge_gamma
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-16T02:23:31.86041+00:00
-- url     : https://prove2.me/theorems/307426b4-5910-5623-9624-27bdfe23848b
-- title:
--   [gamma] Base-level envelope dominates the gap constant: $\hat g(y,150000)\ge 0.0121$ for $y\ge 10^{25}$
-- statement:
--   True-gamma gamma-safe mirror of Helfgott.ghatYbook_r0_ge. ## The base level dominates the gap constant
--
--   For $y\ge 10^{25}$, the minor-arc envelope at the base level $n=150000$ is bounded below by the gap constant:
--   $$\hat g(y,150000)\;\ge\;0.0121,$$
--   where `ghatYbook y n` is the book-normalisation envelope
--   $$\hat g(y,n)=1.398\max\bigl(g_x(y,n),h(y)\bigr)+\frac{17}{3}\Bigl(\frac{670}{n}\Bigr)^3 .$$
--   The lower bound follows from $g_x(y,150000)\ge 0.01$ for $y\ge 10^{25}$ and the positivity of the remaining terms.
--
--   This numerical comparison is what allows the base gap bound $0.0121\,y$ (Helfgott, Corollary 7.1.3) to be absorbed into $y\,\hat g(y,150000)$, giving the base-level pointwise envelope off the major arcs $\mathfrak M_{8,150000}(x)$.
--
--   Source: `calr3/ternary-goldbach`, `TernaryGoldbach/MinorArcs/MinorTotal.lean`, theorem `ghatY_r0_ge` (via `gx_r0_ge`), transcribed in book normalisation as `ghatYbook`.
-- source:
--   True-gamma mirror of Helfgott.ghatYbook_r0_ge; calr3/ternary-goldbach, TernaryGoldbach/MinorArcs/MinorTotal.lean, theorem ghatY_r0_ge (via gx_r0_ge); book normalisation ghatYbook

import Definitions.hex_4d.hex_57.Def_Helfgott_MinorTotalNumericsGamma

namespace Helfgott

theorem ghatYbook_r0_ge_gamma {y : ℝ} (hy : 1e25 ≤ y) : 0.0121 ≤ ghatYbook y 150000 := by sorry

end Helfgott
