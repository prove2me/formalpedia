-- Prove2me | Theorems.hex_24.hex_f8.Thm_HeisenbergDavenport_det2_add_right
-- name    : HeisenbergDavenport.det2_add_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:00:02.436851+00:00
-- url     : https://prove2.me/theorems/24f89128-ff26-569d-90ce-4de439203f43
-- title:
--   Det2 add right (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.det2_add_right` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L57-L61

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.det2_add_right (u v w : HElem) :
    det2 u ⟨v.x + w.x, v.y + w.y, 0⟩ = det2 u v + det2 u w := by sorry
