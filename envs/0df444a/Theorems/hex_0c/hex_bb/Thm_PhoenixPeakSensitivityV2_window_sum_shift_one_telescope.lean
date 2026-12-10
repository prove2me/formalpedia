-- Prove2me | Theorems.hex_0c.hex_bb.Thm_PhoenixPeakSensitivityV2_window_sum_shift_one_telescope
-- name    : PhoenixPeakSensitivityV2.window_sum_shift_one_telescope
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:41:25.078725+00:00
-- url     : https://prove2.me/theorems/0cbb11e8-5f49-5223-a909-ab6766349b52
-- title:
--   Window sum shift one telescope: Theorem 1 (Exact One-Step Endpoint Telescoping Identity):
-- statement:
--   Theorem 1 (Exact One-Step Endpoint Telescoping Identity):
--       For EVERY trace `p`, start index `t`, and window length `W`:
--       `windowSum p (t + 1) W - windowSum p t W = p (t + W) - p t`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.window_sum_shift_one_telescope` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L87-L98

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.window_sum_shift_one_telescope (p : Nat → Int) (t W : Nat) :
    windowSum p (t + 1) W - windowSum p t W = p (t + W) - p t := by sorry
