-- Prove2me | Theorems.hex_35.hex_5c.Thm_YmBhanotCreutz_succ_mul_pure
-- name    : YmBhanotCreutz.succ_mul_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:41:12.512674+00:00
-- url     : https://prove2.me/theorems/355c0782-a704-5b8b-88a6-951b16fd71e5
-- title:
--   Succ mul pure (ARR-2026-2REP33AHMC8FMVFC)
-- statement:
--   Formalized theorem `YmBhanotCreutz.succ_mul_pure` from **Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-Adjoint (Bhanot-Creutz) Lattice Yang-Mills Theory** (`ARR-2026-2REP33AHMC8FMVFC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BhanotCreutzCerts.lean` (`ARR-2026-2REP33AHMC8FMVFC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-A", AIRR.SCIENCE record ARR-2026-2REP33AHMC8FMVFC, https://airr.science/papers/ARR-2026-2REP33AHMC8FMVFC/ (DOI: 10.5281/zenodo.24653402) — src/lean/BhanotCreutzCerts.lean#L46-L54

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem YmBhanotCreutz.succ_mul_pure (a b : Nat) : Nat.succ a * b = a * b + b := by sorry
