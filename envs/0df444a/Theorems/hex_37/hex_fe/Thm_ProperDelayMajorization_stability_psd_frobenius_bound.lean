-- Prove2me | Theorems.hex_37.hex_fe.Thm_ProperDelayMajorization_stability_psd_frobenius_bound
-- name    : ProperDelayMajorization.stability_psd_frobenius_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:14:21.930047+00:00
-- url     : https://prove2.me/theorems/37fecaf0-1dba-535e-9b1a-cf6432ce1e29
-- title:
--   Stability psd frobenius bound: Gap-free Frobenius stability bound for PSD generators (Theorem 6.4):
-- statement:
--   Gap-free Frobenius stability bound for PSD generators (Theorem 6.4):
--       If `Q ⪰ 0` (`a c ≥ s²`), then `(a - s)² + (c - s)² ≤ (a + c)(a + c - 2s)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.stability_psd_frobenius_bound` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L391-L396

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.stability_psd_frobenius_bound {a c s : Int} (hdet : 0 ≤ a * c - s * s) :
    (a - s) * (a - s) + (c - s) * (c - s) ≤ (a + c) * (a + c - 2 * s) := by sorry
