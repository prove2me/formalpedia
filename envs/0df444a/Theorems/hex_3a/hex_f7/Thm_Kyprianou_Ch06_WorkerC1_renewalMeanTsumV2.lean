-- Prove2me | Theorems.hex_3a.hex_f7.Thm_Kyprianou_Ch06_WorkerC1_renewalMeanTsumV2
-- name    : Kyprianou.Ch06.WorkerC1.renewalMeanTsumV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T07:15:59.774902+00:00
-- url     : https://prove2.me/theorems/3af75a80-8899-53d3-bec5-6468a3081b83
-- title:
--   Renewal mean geometric series
-- statement:
--   Geometric tsum for the renewal mean: sum_i q^i = 1/(1-q); gives E[V_n]=c_n sum q_n^i = 1.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 regular branch M16; analytic core of E[V_n]=1.

import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Basic
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC1.renewalMeanTsumV2
    (q : Real) (hq0 : 0 ≤ q) (hq1 : q < 1) : ∑' i, q ^ i = 1 / (1 - q) := by sorry
