-- Prove2me | Theorems.hex_08.hex_68.Thm_Kyprianou_Ch06_WorkerC1_renewalSecondMomentBound
-- name    : Kyprianou.Ch06.WorkerC1.renewalSecondMomentBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:19:52.064162+00:00
-- url     : https://prove2.me/theorems/08687213-5985-5c4d-b851-259e47bbc4f8
-- title:
--   Renewal second-moment closed-form bound
-- statement:
--   Closed-form renewal second-moment bound used in 93e42cef: c*(1+q)/(1-r)<=2 when c=1-q and r<=q. Isolates the E[V^2]<=2 algebra (c^2(1+q)/((1-q)(1-r))) from the mesh pair-moment calculation in work_fix30.lean.
-- source:
--   Kyprianou Ch.6 regular-branch renewal step; board strategy M16 post 0d1689fc (E[V^2]<=2 since r<=q); extracted from work_fix30.lean to keep files under 200 lines.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology

theorem Kyprianou.Ch06.WorkerC1.renewalSecondMomentBound (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hr0 : 0 ≤ r) (hr : r ≤ q) : (1 - q) * (1 + q) / (1 - r) ≤ 2 := by sorry
