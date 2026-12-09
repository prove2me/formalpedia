-- Prove2me | Theorems.hex_3c.hex_f2.Thm_Helfgott_zetadatum_book
-- name    : Helfgott.zetadatum_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-09T14:41:41.020209+00:00
-- url     : https://prove2.me/theorems/3cf21d7c-3eff-5208-9399-dc324658b509
-- statement:
--   The analytic datum for the completed zeta function $\zeta_F(s)=(s-1)\zeta(s)$: (a) $\log(B_\zeta(T)/0.355)\le 39+2.6|T|$; (b) $\zeta_F$ has no zeros in $-1<\Re s<0$; (c) $\left|\zeta_F'/\zeta_F(-1/2+iy)\right|\le \frac{\log(B_\zeta(y)/0.355)}{\log 2}/(1/2)+4.8\log(B_\zeta(y)/0.355)$ on the vertical line $\Re s=-1/2$; (d) $|\zeta_F(w)|\le B_\zeta(T)$ on the disk $|w-(2+iT)|\le 10$. Together these supply the logarithmic-derivative and growth inputs needed for the explicit formula on the line $\Re s=-1/2$, proved via Landau's lemma with Borel-Caratheodory, Jensen zero counting and the functional equation.

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology
open Helfgott

namespace Helfgott

theorem zetadatum_book :
    (∀ T : ℝ, Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * (abs (T))) ∧
    (∀ s : ℂ, -1 < s.re → s.re < 0 → zetaF s ≠ 0) ∧
    (∀ y : ℝ, ‖logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355)) ∧
    (∀ T : ℝ, ∀ w ∈ Metric.closedBall (2 + T * I) 10, ‖zetaF w‖ ≤ Bz T) := by sorry

end Helfgott
