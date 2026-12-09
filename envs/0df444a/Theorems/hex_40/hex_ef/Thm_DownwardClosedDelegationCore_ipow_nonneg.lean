-- Prove2me | Theorems.hex_40.hex_ef.Thm_DownwardClosedDelegationCore_ipow_nonneg
-- name    : DownwardClosedDelegationCore.ipow_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T04:55:43.213806+00:00
-- url     : https://prove2.me/theorems/40ef278c-7305-5891-86e3-e4a80c63b2f1
-- title:
--   Ipow nonneg (ARR-2026-33WRPE9H2N84PR9Q)
-- statement:
--   Formalized theorem `DownwardClosedDelegationCore.ipow_nonneg` from **Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds** (`ARR-2026-33WRPE9H2N84PR9Q`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/DownwardClosedDelegationCore.lean` (`ARR-2026-33WRPE9H2N84PR9Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Improved Downward-Closed Delegation Bounds", AIRR.SCIENCE record ARR-2026-33WRPE9H2N84PR9Q, https://airr.science/papers/ARR-2026-33WRPE9H2N84PR9Q/ (DOI: 10.5281/zenodo.24645622) â€” lean/DownwardClosedDelegationCore.lean#L21-L24

import Definitions.hex_8f.hex_83.Def_DownwardClosedDelegationCore_84PR9Q

open DownwardClosedDelegationCore

theorem DownwardClosedDelegationCore.ipow_nonneg (x : Int) (hx : 0 ≤ x) (n : Nat) : 0 ≤ ipow x n := by sorry
