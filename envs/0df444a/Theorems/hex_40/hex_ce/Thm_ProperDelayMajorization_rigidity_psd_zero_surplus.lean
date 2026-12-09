-- Prove2me | Theorems.hex_40.hex_ce.Thm_ProperDelayMajorization_rigidity_psd_zero_surplus
-- name    : ProperDelayMajorization.rigidity_psd_zero_surplus
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:14:28.494547+00:00
-- url     : https://prove2.me/theorems/40cea1e0-f518-56de-b9bf-e612f2cdbdb4
-- title:
--   Rigidity psd zero surplus: Exact rigidity (Theorem 6.3, 2x2 core):
-- statement:
--   Exact rigidity (Theorem 6.3, 2x2 core):
--       For `Q ⪰ 0`, saturating `tr Q = 2 s` forces `a = s` and `c = s`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ProperDelayMajorization.rigidity_psd_zero_surplus` from `lean/ProperDelayMajorization.lean` (`ARR-2026-127X6SRKAV9ZSVFM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proper-Delay Spectra Majorize Subspace Rotation: Exact Finsler Resource Laws for Passive Networks", AIRR.SCIENCE record ARR-2026-127X6SRKAV9ZSVFM, https://airr.science/papers/ARR-2026-127X6SRKAV9ZSVFM/ â€” lean/ProperDelayMajorization.lean#L398-L413

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem ProperDelayMajorization.rigidity_psd_zero_surplus {a c s : Int}
    (hdet : 0 ≤ a * c - s * s) (hsat : a + c = 2 * s) :
    a = s ∧ c = s := by sorry
