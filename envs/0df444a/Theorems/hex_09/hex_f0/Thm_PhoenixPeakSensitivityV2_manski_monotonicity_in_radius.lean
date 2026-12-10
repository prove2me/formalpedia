-- Prove2me | Theorems.hex_09.hex_f0.Thm_PhoenixPeakSensitivityV2_manski_monotonicity_in_radius
-- name    : PhoenixPeakSensitivityV2.manski_monotonicity_in_radius
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:43:35.83702+00:00
-- url     : https://prove2.me/theorems/09f03c90-6d92-51f3-a3b2-db9b59c05131
-- title:
--   Manski monotonicity in radius: Theorem 13 (Monotonicity of Manski Lower Bound in Actual Clock-Uncertainty Radius `Δ`):
-- statement:
--   Theorem 13 (Monotonicity of Manski Lower Bound in Actual Clock-Uncertainty Radius `Δ`):
--       Increasing the discrete clock-uncertainty radius (`Δ1 <= Δ2`) monotonically decreases the
--       Manski avoided-load lower bound on ANY trace `p`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.manski_monotonicity_in_radius` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L446-L454

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.manski_monotonicity_in_radius (p : Nat → Int) (refSum epsLo : Int)
    (t0 W Δ1 Δ2 : Nat) (hle : Δ1 ≤ Δ2) :
    refSum - epsLo - windowMaxOverRadius p t0 W Δ2 ≤
    refSum - epsLo - windowMaxOverRadius p t0 W Δ1 := by sorry
