-- Prove2me | Theorems.hex_2d.hex_51.Thm_YM246_d4_site_reflection_preserves_parity
-- name    : YM246.d4_site_reflection_preserves_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:38:09.417068+00:00
-- url     : https://prove2.me/theorems/2d51376a-9e5d-5bc8-8896-01ada7472fab
-- title:
--   D4 site reflection preserves parity (ARR-2026-3CCKMJ43D99DATBP)
-- statement:
--   Formalized theorem `YM246.d4_site_reflection_preserves_parity` from **Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Lattice Gauge Theory on D4 and Z4** (`ARR-2026-3CCKMJ43D99DATBP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-3CCKMJ43D99DATBP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Adjoint-Curvature Rigidity, Physical-Space Reflection-Positivity Dichotomy, and Non-Perturbative Bulk Transition Brackets for 4D SU(N) Bhanot-Creutz Latti", AIRR.SCIENCE record ARR-2026-3CCKMJ43D99DATBP, https://airr.science/papers/ARR-2026-3CCKMJ43D99DATBP/ — src/lean/Core.lean#L105-L108

import Definitions.hex_e6.hex_6a.Def_Core_9DATBP

open YM246

theorem YM246.d4_site_reflection_preserves_parity (x0 x1 x2 x3 m : Int)
    (heven : (x0 + x1 + x2 + x3) % 2 = 0) :
    ((2 * m - x0) + x1 + x2 + x3) % 2 = 0 := by sorry
