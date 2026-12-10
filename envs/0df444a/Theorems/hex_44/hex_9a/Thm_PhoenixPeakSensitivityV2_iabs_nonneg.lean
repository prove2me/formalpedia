-- Prove2me | Theorems.hex_44.hex_9a.Thm_PhoenixPeakSensitivityV2_iabs_nonneg
-- name    : PhoenixPeakSensitivityV2.iabs_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:40:33.682532+00:00
-- url     : https://prove2.me/theorems/449a834f-40bb-5d42-9309-2fb7073c22e9
-- title:
--   Iabs nonneg (ARR-2026-719P30AK2R9AGVKP)
-- statement:
--   Formalized theorem `PhoenixPeakSensitivityV2.iabs_nonneg` from **How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial** (`ARR-2026-719P30AK2R9AGVKP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L37-L38

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.iabs_nonneg (x : Int) : 0 ≤ iabs x := by sorry
