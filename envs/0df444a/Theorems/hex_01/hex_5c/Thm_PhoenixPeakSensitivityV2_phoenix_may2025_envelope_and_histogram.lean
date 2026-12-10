-- Prove2me | Theorems.hex_01.hex_5c.Thm_PhoenixPeakSensitivityV2_phoenix_may2025_envelope_and_histogram
-- name    : PhoenixPeakSensitivityV2.phoenix_may2025_envelope_and_histogram
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:42:19.864979+00:00
-- url     : https://prove2.me/theorems/015c1cf7-6944-593b-ad7d-0e71fab15232
-- title:
--   Phoenix may2025 envelope and histogram: Theorem 16 (Full May 2025 SRP 31-Day Calendar Envelope & Peak Distribution — Zero Axioms):
-- statement:
--   Theorem 16 (Full May 2025 SRP 31-Day Calendar Envelope & Peak Distribution — Zero Axioms):
--       Certifies the 31-day peak-hour partition (`2 + 6 + 11 + 10 + 2 = 31`), that >67% of May 2025
--       days peak in HE 18-19 (`21/31 > 67/100`), and that the full-month calendar envelope spans
--       strictly more than `32.35` percentage points (`qRatioHE16S - qRatioHE19S > 3235/10000`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PhoenixPeakSensitivityV2.phoenix_may2025_envelope_and_histogram` from `src/lean/PhoenixPeakSensitivityV2.lean` (`ARR-2026-719P30AK2R9AGVKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "How much power did an AI cluster draw at the grid peak? A two-date reconstruction of the Phoenix field trial", AIRR.SCIENCE record ARR-2026-719P30AK2R9AGVKP, https://airr.science/papers/ARR-2026-719P30AK2R9AGVKP/ (DOI: 10.5281/zenodo.24658564) — src/lean/PhoenixPeakSensitivityV2.lean#L499-L509

import Definitions.hex_bb.hex_55.Def_PhoenixPeakSensitivityV2_9AGVKP

open PhoenixPeakSensitivityV2

theorem PhoenixPeakSensitivityV2.phoenix_may2025_envelope_and_histogram :
    (2 + 6 + 11 + 10 + 2 = 31) ∧
    qLt ⟨67, 100, by decide⟩ ⟨21, 31, by decide⟩ ∧
    qLt ⟨3235, 10000, by decide⟩ (qSub qRatioHE16S qRatioHE19S) ∧
    qLt ⟨6663, 10000, by decide⟩ qRatioHE19S ∧ qLt qRatioHE19S ⟨6664, 10000, by decide⟩ ∧
    qLt ⟨9549, 10000, by decide⟩ qRatioHE21S ∧ qLt qRatioHE21S ⟨9550, 10000, by decide⟩ := by sorry
