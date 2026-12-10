-- Prove2me | Theorems.hex_2a.hex_d5.Thm_PhoenixPeakSensitivityV2_window_envelope_contains
-- name    : PhoenixPeakSensitivityV2.window_envelope_contains
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:41:50.149321+00:00
-- url     : https://prove2.me/theorems/2ad508b2-72bc-5d4c-b3ec-ed002dbf1579
-- title:
--   Window envelope contains: Every discrete window index `idx ∈ [t0 - Δ, t0 + Δ]` is bracketed by
-- statement:
--   Every discrete window index `idx ∈ [t0 - Δ, t0 + Δ]` is bracketed by
--       `[windowMinOverRadius p t0 W Δ, windowMaxOverRadius p t0 W Δ]`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.window_envelope_contains` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L344-L362

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.window_envelope_contains (p : Nat → Int) (t0 W Δ idx : Nat)
    (hlo : t0 - Δ ≤ idx) (hhi : idx ≤ t0 + Δ) :
    windowMinOverRadius p t0 W Δ ≤ windowSum p idx W ∧
    windowSum p idx W ≤ windowMaxOverRadius p t0 W Δ := by sorry
