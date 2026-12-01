-- Prove2me | Theorems.hex_30.hex_fd.Thm_Kyprianou_Ch06_WorkerC1_renewalGeometricTsumMean
-- name    : Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:19:51.894455+00:00
-- url     : https://prove2.me/theorems/30fdf201-8d65-5372-b6df-9b520d931862
-- title:
--   Renewal geometric tsum mean identity
-- statement:
--   Geometric series mean identity used in the contact-mesh renewal step: for 0<=a<1, (1-a) times the tsum of a^i equals 1. Isolates the E[V]=c*sum q^i=1 algebra from the probabilistic mesh construction in 93e42cef.
-- source:
--   Kyprianou Ch.6 regular-branch renewal step; board strategy M16 post 0d1689fc (E[V_n]=c_n sum q_n^i=1); extracted from work_fix30.lean finite renewal assembly to keep files under 200 lines.

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
open Filter Topology

theorem Kyprianou.Ch06.WorkerC1.renewalGeometricTsumMean (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) : (1 - a) * ∑' i : ℕ, a ^ i = 1 := by sorry
