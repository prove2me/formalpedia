-- Prove2me | Theorems.hex_24.hex_66.Thm_DownwardClosedDelegationCore_bernstein_positive_cone
-- name    : DownwardClosedDelegationCore.bernstein_positive_cone
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:57:31.16228+00:00
-- url     : https://prove2.me/theorems/24662ce9-806f-51ab-94e5-dc2b72e549b5
-- title:
--   Bernstein positive cone: Theorem 2 (Universal Arbitrary-Degree Bernstein Positivity Cone):
-- statement:
--   Theorem 2 (Universal Arbitrary-Degree Bernstein Positivity Cone):
--       For EVERY degree d : Nat, ALL nonnegative weights c : Nat -> Int (c k >= 0 for k <= d),
--       and ALL x, y >= 0, the Bernstein-basis polynomial sum_{k=0}^d c_k * B_{d,k}(x, y) is >= 0!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DownwardClosedDelegationCore.bernstein_positive_cone` from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L173-L186

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.bernstein_positive_cone (d : Nat) (c : Nat → Int) (x y : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : ∀ k, k ≤ d → 0 ≤ c k) :
    0 ≤ sumTo d (fun k => c k * bernsteinTerm d k x y) := by sorry
