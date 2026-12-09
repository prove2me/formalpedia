-- Prove2me | Theorems.hex_22.hex_7a.Thm_DownwardClosedDelegationCore_bernstein_partition_of_unity
-- name    : DownwardClosedDelegationCore.bernstein_partition_of_unity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:57:46.289743+00:00
-- url     : https://prove2.me/theorems/227aa2ec-a293-54a4-8256-d13c9df468ff
-- title:
--   Bernstein partition of unity: Theorem 1 (Universal Arbitrary-Degree Binomial-Bernstein Partition of Unity):
-- statement:
--   Theorem 1 (Universal Arbitrary-Degree Binomial-Bernstein Partition of Unity):
--       For EVERY degree d : Nat and ALL x, y : Int:
--         sum_{k = 0}^{d} C(d, k) * x^k * y^(d - k) = (x + y)^d!
--       In particular, on the homogeneous simplex x + y = S (e.g. y = S - x),
--       the Bernstein basis sums identically to S^d!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DownwardClosedDelegationCore.bernstein_partition_of_unity` from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L80-L171

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.bernstein_partition_of_unity (d : Nat) (x y : Int) :
    sumTo d (fun k => bernsteinTerm d k x y) = ipow (x + y) d := by sorry
