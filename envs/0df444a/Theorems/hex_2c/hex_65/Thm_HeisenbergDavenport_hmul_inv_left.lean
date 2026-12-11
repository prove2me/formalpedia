-- Prove2me | Theorems.hex_2c.hex_65.Thm_HeisenbergDavenport_hmul_inv_left
-- name    : HeisenbergDavenport.hmul_inv_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:38.102978+00:00
-- url     : https://prove2.me/theorems/2c65dd2f-0d97-5ecd-827a-e679626e5113
-- title:
--   Hmul inv left (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.hmul_inv_left` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L102-L107

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hmul_inv_left (k : Nat) (u : HElem) : hmul k (hinv u) u = hone := by sorry
