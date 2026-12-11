-- Prove2me | Theorems.hex_26.hex_7e.Thm_SLkWildCore_discharging_global_two_fifths
-- name    : SLkWildCore.discharging_global_two_fifths
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:15:59.452108+00:00
-- url     : https://prove2.me/theorems/267ee746-9b93-556e-aa3e-2784ad3f38da
-- title:
--   Discharging global two fifths: Conservation step of the 20-charge discharging argument:
-- statement:
--   Conservation step of the 20-charge discharging argument:
--       20 * |W| <= 8 * |W| + 8 * |U| implies 5 * |W| <= 2 * (|W| + |U|).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SLkWildCore.discharging_global_two_fifths` from `src/lean/SLkWildCore.lean` (`ARR-2026-2CENJW9FJX869AMT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Wild Density of SL_2- and SL_k-Tilings over Commutative Rings: Complete Classification for Finite Rings, Middle-Row Rank-Drop Obstructions, and the Rank-3 Phase", AIRR.SCIENCE record ARR-2026-2CENJW9FJX869AMT, https://airr.science/papers/ARR-2026-2CENJW9FJX869AMT/ (DOI: 10.5281/zenodo.24641738) — src/lean/SLkWildCore.lean#L226-L230

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config

theorem SLkWildCore.discharging_global_two_fifths (w u : Nat) (h : 20 * w ≤ 8 * w + 8 * u) :
    5 * w ≤ 2 * (w + u) := by sorry
