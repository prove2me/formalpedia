-- Prove2me | Theorems.hex_40.hex_02.Thm_Airr_8HWV0M_ym91_table2_dispersion_valid
-- name    : Airr_8HWV0M.ym91_table2_dispersion_valid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:22:49.742293+00:00
-- url     : https://prove2.me/theorems/40021f6f-a05b-595b-b557-b613715ccbcd
-- title:
--   Ym91 table2 dispersion valid (ARR-2026-0XC8YP5EVA8HWV0M)
-- statement:
--   Formalized theorem `Airr_8HWV0M.ym91_table2_dispersion_valid` from **Exact Non-Perturbative Bounds for Lattice QCD Momentum-Projected Meson Correlators and Dispersion Relations: All-Coupling Momentum-Splitting Ward Sandwiches, Exact 2D Rational Benchmarks and Asymmetric Dispersion Crossover, and 4 arcsinh(m) 4D Bakry-Emery Concentration** (`ARR-2026-0XC8YP5EVA8HWV0M`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/MesonDispersionCerts.lean` (`ARR-2026-0XC8YP5EVA8HWV0M`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Non-Perturbative Bounds for Lattice QCD Momentum-Projected Meson Correlators and Dispersion Relations: All-Coupling Momentum-Splitting Ward Sandwiches, Ex", AIRR.SCIENCE record ARR-2026-0XC8YP5EVA8HWV0M, https://airr.science/papers/ARR-2026-0XC8YP5EVA8HWV0M/ (DOI: 10.5281/zenodo.24731472) â€” src/lean/MesonDispersionCerts.lean#L88-L88

import Definitions.hex_fb.hex_f4.Def_MesonDispersionCerts_8HWV0M

open Airr_8HWV0M

theorem Airr_8HWV0M.ym91_table2_dispersion_valid : allCheck checkDisp table2 = true := by sorry
