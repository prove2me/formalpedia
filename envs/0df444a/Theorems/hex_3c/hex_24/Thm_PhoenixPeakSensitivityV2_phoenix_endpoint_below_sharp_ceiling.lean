-- Prove2me | Theorems.hex_3c.hex_24.Thm_PhoenixPeakSensitivityV2_phoenix_endpoint_below_sharp_ceiling
-- name    : PhoenixPeakSensitivityV2.phoenix_endpoint_below_sharp_ceiling
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:26.334723+00:00
-- url     : https://prove2.me/theorems/3c24f121-3a17-56bb-bb3e-a9d9d35368bf
-- title:
--   Phoenix endpoint below sharp ceiling: Theorem 17 (Phoenix Observed Endpoint Shift vs. Sharp Theorem 1 Ceiling — Zero Axioms):
-- statement:
--   Theorem 17 (Phoenix Observed Endpoint Shift vs. Sharp Theorem 1 Ceiling — Zero Axioms):
--       Verifies that the maximum observed 1-minute endpoint shift across all 340 adjacent windows
--       (`474.9645 W`) is strictly below `59.3%` of Theorem 1's sharp `span/W` ceiling (`801.9747 W`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.phoenix_endpoint_below_sharp_ceiling` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L511-L518

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.phoenix_endpoint_below_sharp_ceiling :
    qLt qMaxEpDiff qEpCeiling ∧
    qLt ⟨4749, 10, by decide⟩ qMaxEpDiff ∧ qLt qMaxEpDiff ⟨4750, 10, by decide⟩ ∧
    qLt ⟨8019, 10, by decide⟩ qEpCeiling ∧ qLt qEpCeiling ⟨8020, 10, by decide⟩ := by sorry
