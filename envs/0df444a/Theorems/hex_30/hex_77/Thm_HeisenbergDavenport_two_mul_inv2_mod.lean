-- Prove2me | Theorems.hex_30.hex_77.Thm_HeisenbergDavenport_two_mul_inv2_mod
-- name    : HeisenbergDavenport.two_mul_inv2_mod
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:59:23.819769+00:00
-- url     : https://prove2.me/theorems/3077bc5d-1a5b-5ab5-bd8e-65b29be4185f
-- title:
--   Two mul inv2 mod (ARR-2026-39K6N8BVAF8MG8J9)
-- statement:
--   Formalized theorem `HeisenbergDavenport.two_mul_inv2_mod` from **On the Large Davenport Constant of the Finite Heisenberg Group** (`ARR-2026-39K6N8BVAF8MG8J9`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L24-L27

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.two_mul_inv2_mod (k : Nat) : (2 * inv2 k) % pInt k = 1 % pInt k := by sorry
