-- Prove2me | Theorems.hex_0d.hex_8d.Thm_NullConeCornerMatchingClock_two_sheet_distance_forces_clock
-- name    : NullConeCornerMatchingClock.two_sheet_distance_forces_clock
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T17:55:51.64274+00:00
-- url     : https://prove2.me/theorems/0d8d2fab-a503-413f-ae8f-63be0823c6cc
-- title:
--   Two-collar clock lower bound from an endpoint mismatch
-- statement:
--   Fix $0<d<1$, $D\ge0$, and positive clock integrals $J_L,J_R$. Let $L,R$ be real numbers with $D\le L+R$ and suppose
--   $$L^2\le\frac{8d}{1-d}[\log(J_L/d)+2],
--   \qquad R^2\le\frac{8d}{1-d}[\log(J_R/d)+2].$$
--   Then
--   $$J_L+J_R\ge d\exp\!\left(\frac{(1-d)D^2}{32d}-2\right).$$
--   In the collar application $L,R$ are lengths and $D$ is the mismatch between their inner endpoints.
-- source:
--   Scalar consequence of the focusing and optical clock formulas in Chandrasekaran (2026), https://arxiv.org/html/2611.34924v1#S3.E27

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open MeasureTheory Set
open scoped Interval

theorem NullConeCornerMatchingClock.two_sheet_distance_forces_clock
    {D L R JL JR d : ℝ} (hd : 0 < d) (hd1 : d < 1)
    (hD : 0 ≤ D) (hJL : 0 < JL) (hJR : 0 < JR) (hMatch : D ≤ L + R)
    (hL : L ^ 2 ≤ 8*d / (1-d) * (Real.log (JL/d) + 2))
    (hR : R ^ 2 ≤ 8*d / (1-d) * (Real.log (JR/d) + 2)) :
    d * Real.exp ((1-d)*D^2/(32*d)-2) ≤ JL + JR := by sorry
