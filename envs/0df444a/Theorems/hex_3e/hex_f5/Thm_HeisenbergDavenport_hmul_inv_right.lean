-- Prove2me | Theorems.hex_3e.hex_f5.Thm_HeisenbergDavenport_hmul_inv_right
-- name    : HeisenbergDavenport.hmul_inv_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:44.165513+00:00
-- url     : https://prove2.me/theorems/3ef54675-5ce1-5059-b3e8-f15420b2fd51
-- title:
--   Hmul inv right (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hmul_inv_right` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L109-L114

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hmul_inv_right (k : Nat) (u : HElem) : hmul k u (hinv u) = hone := by sorry
