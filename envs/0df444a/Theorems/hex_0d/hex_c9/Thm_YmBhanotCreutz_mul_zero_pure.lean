-- Prove2me | Theorems.hex_0d.hex_c9.Thm_YmBhanotCreutz_mul_zero_pure
-- name    : YmBhanotCreutz.mul_zero_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:40:27.802731+00:00
-- url     : https://prove2.me/theorems/0dc987c0-6931-5ec8-bc9f-45e468aac9a6
-- title:
--   Mul zero pure (ARR-2026-2REP33AHMC8FMVFC)
-- statement:
--   Formalized theorem `YmBhanotCreutz.mul_zero_pure` from **Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-Adjoint (Bhanot-Creutz) Lattice Yang-Mills Theory** (`ARR-2026-2REP33AHMC8FMVFC`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BhanotCreutzCerts.lean` (`ARR-2026-2REP33AHMC8FMVFC`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Z_2-Center Confinement vs. All-Coupling Adjoint Screening and Two-Parameter Variational Free-Energy Enclosures in d-Dimensional SU(2) Fundamental-A", AIRR.SCIENCE record ARR-2026-2REP33AHMC8FMVFC, https://airr.science/papers/ARR-2026-2REP33AHMC8FMVFC/ (DOI: 10.5281/zenodo.24653402) — src/lean/BhanotCreutzCerts.lean#L39-L39

import Definitions.hex_3e.hex_7b.Def_BhanotCreutzCerts_8FMVFC

open YmBhanotCreutz

theorem YmBhanotCreutz.mul_zero_pure (a : Nat) : a * 0 = 0 := by sorry
