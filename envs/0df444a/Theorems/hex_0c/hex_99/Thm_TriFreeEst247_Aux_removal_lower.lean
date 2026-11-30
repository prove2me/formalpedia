-- Prove2me | Theorems.hex_0c.hex_99.Thm_TriFreeEst247_Aux_removal_lower
-- name    : TriFreeEst247.Aux.removal_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:12:58.354954+00:00
-- url     : https://prove2.me/theorems/0c998112-05f3-5b7e-9acf-cab410294485
-- title:
--   Lower bound on the removal parameter
-- statement:
--   Let $0<\varepsilon<1$ and let $R_\triangle(\varepsilon)$ be the triangle removal parameter: the infimum of all $R\ge1$ such that every $n$-vertex graph ($n\ge1$) at distance at least $\varepsilon$ from triangle-freeness (distance normalized by $n^2$) contains at least $n^3/R$ triangles. Then
--
--   $$
--   \frac1\varepsilon\le 64\,R_\triangle(\varepsilon).
--   $$
--
--   This elementary bound lets polynomial bounds in $1/\varepsilon$ be absorbed into polynomial bounds in the removal parameter.
--
--   **Formalization Note** The removal parameter is an extended nonnegative real (infinite when no bound exists); the inequality is stated in $[0,\infty]$.
-- source:
--   Shapira–Kushnir, Triangle-Freeness: Estimation Is as Easy as Testing (STOC 2027 #247), §2 (removal parameter, p.6); auxiliary bound used in the proof of Theorem 1.1 (p.3).

import Mathlib
import Definitions.hex_1b.hex_8d.Def_TriFreeEst247_Main_GraphModel

open scoped ENNReal

namespace TriFreeEst247.Aux
open TriFreeEst247.Main

theorem removal_lower (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    ENNReal.ofReal (1 / ε) ≤ 64 * removalParameter ε := by sorry

end TriFreeEst247.Aux
