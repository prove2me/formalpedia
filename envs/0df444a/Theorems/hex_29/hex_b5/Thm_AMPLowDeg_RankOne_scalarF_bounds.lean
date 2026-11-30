-- Prove2me | Theorems.hex_29.hex_b5.Thm_AMPLowDeg_RankOne_scalarF_bounds
-- name    : AMPLowDeg.RankOne.scalarF_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:28:42.07287+00:00
-- url     : https://prove2.me/theorems/29b57b98-f737-562d-bc54-556ac8d8d321
-- title:
--   Bounds on the scalar overlap function
-- statement:
--   For a prior with all moments finite and every $s\ge0$, $(\mathbb E\Theta)^2\le F(s)\le m_2$, where $F(s)=\mathbb E[\eta_s(s\Theta+\sqrt sZ)^2]$ and $F(0)=(\mathbb E\Theta)^2$ (conditional Jensen).
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Section A.4, p. 24

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib

open MeasureTheory ProbabilityTheory
open Classical

namespace AMPLowDeg.RankOne

theorem scalarF_bounds (π : Measure ℝ) [IsProbabilityMeasure π] (hmom : AllMomentsFinite π)
    (s : ℝ) (hs : 0 ≤ s) : mean π ^ 2 ≤ scalarF π s ∧ scalarF π s ≤ m2 π := by sorry

end AMPLowDeg.RankOne
