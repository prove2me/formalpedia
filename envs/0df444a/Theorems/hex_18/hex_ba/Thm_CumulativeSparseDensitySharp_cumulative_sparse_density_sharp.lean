-- Prove2me | Theorems.hex_18.hex_ba.Thm_CumulativeSparseDensitySharp_cumulative_sparse_density_sharp
-- name    : CumulativeSparseDensitySharp.cumulative_sparse_density_sharp
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T11:35:47.854698+00:00
-- url     : https://prove2.me/theorems/18ba7ed8-a961-53ce-9d34-6ceedf0f0a8b
-- title:
--   Sharp cumulative bound under a sparse exponential density ceiling
-- statement:
--   For each fixed real β with 0 < β < 1, there are positive constants and sufficiently-large-n thresholds (allowed to depend on β) such that Σ_{m=0}^n 2^(m^β) ≤ C n^(1−β)2^(n^β). More generally, the same upper order holds uniformly for every integer-valued per-level count sequence a_m with a_m ≤ 2^m and a_m ≤ 2^(m^β) at every level. The order is sharp for actual integer counts: there is one sequence of feasible per-level counts satisfying both pointwise bounds whose cumulative count is at least c n^(1−β)2^(n^β) for every sufficiently large n. Thus the factor n^(1−β) cannot be improved in order from the pointwise density hypothesis alone.
-- source:
--   P01 candidate event P01:282; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Definitions.hex_4c.hex_24.Def_T69P01SparseDensity

theorem CumulativeSparseDensitySharp.cumulative_sparse_density_sharp (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) : CumulativeSparseDensitySharp.SharpCumulativeDensity β := by sorry
