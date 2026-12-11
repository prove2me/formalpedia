-- Prove2me | Theorems.hex_2a.hex_74.Thm_HeisenbergDavenport_centralSum_append
-- name    : HeisenbergDavenport.centralSum_append
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:08.909344+00:00
-- url     : https://prove2.me/theorems/2a74eb86-370a-540a-8695-fdb06cd65fe5
-- title:
--   Central Sum append (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.centralSum_append` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L207-L211

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.centralSum_append (l1 l2 : List HElem) :
    centralSum (l1 ++ l2) = centralSum l1 + centralSum l2 := by sorry
