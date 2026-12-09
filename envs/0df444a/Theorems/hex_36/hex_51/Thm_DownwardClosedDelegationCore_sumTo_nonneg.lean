-- Prove2me | Theorems.hex_36.hex_51.Thm_DownwardClosedDelegationCore_sumTo_nonneg
-- name    : DownwardClosedDelegationCore.sumTo_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:56:34.19041+00:00
-- url     : https://prove2.me/theorems/3651d643-c666-5778-b96b-8434e2f11552
-- title:
--   Sum To nonneg (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.sumTo_nonneg` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L47-L54

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.sumTo_nonneg (d : Nat) (f : Nat → Int) (h : ∀ k, k ≤ d → 0 ≤ f k) : 0 ≤ sumTo d f := by sorry
