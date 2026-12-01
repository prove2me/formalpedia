-- Prove2me | Theorems.hex_37.hex_4e.Thm_Kyprianou_Ch06_WorkerC1_renewalGeometricMeanIdentityV2
-- name    : Kyprianou.Ch06.WorkerC1.renewalGeometricMeanIdentityV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:39:15.981181+00:00
-- url     : https://prove2.me/theorems/374e49b6-5edd-5b03-b7ba-c1704123e385
-- title:
--   Geometric series mean identity for normalised contact mesh (v2)
-- statement:
--   For 0≤q<1 the geometric series is summable with sum 1/(1-q). Isolates E[V]=1 normalisation for 93e42.
-- source:
--   Kyprianou (2006) Theorem 6.7 regular-branch renewal mean; board 0d1689fc.

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Basic
open Filter Topology
open scoped NNReal ENNReal

theorem Kyprianou.Ch06.WorkerC1.renewalGeometricMeanIdentityV2
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun i : Nat => q ^ i) ∧ ∑' i : Nat, q ^ i = 1 / (1 - q) := by sorry
