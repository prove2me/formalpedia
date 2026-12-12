-- Prove2me | Theorems.hex_0a.hex_65.Thm_Airr_8QKBGF_SchurGramHouseholderPEnergy_int_sq_nonneg
-- name    : Airr_8QKBGF.SchurGramHouseholderPEnergy.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T18:50:33.497877+00:00
-- url     : https://prove2.me/theorems/0a657c68-18bf-5ceb-a611-56654cecabfb
-- title:
--   Int sq nonneg: ! ## Section 0: Core Integer & Natural Order Helpers
-- statement:
--   ! ## Section 0: Core Integer & Natural Order Helpers
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8QKBGF.SchurGramHouseholderPEnergy.int_sq_nonneg` from `lean/SchurGramHouseholderPEnergy.lean` (`ARR-2026-57KTSAGX2V8QKBGF`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur-Gram Realizability Barriers, Exact Householder Spectral Thresholds (p_c^O(3)=1, p_c^O(inf)=2), Parity Sign-Alternating Dual Polar Graphs 2A_{2d-1}(s), and", AIRR.SCIENCE record ARR-2026-57KTSAGX2V8QKBGF, https://airr.science/papers/ARR-2026-57KTSAGX2V8QKBGF/ — lean/SchurGramHouseholderPEnergy.lean#L18-L25

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem Airr_8QKBGF.SchurGramHouseholderPEnergy.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
