-- Prove2me | Theorems.hex_2a.hex_c7.Thm_HeisenbergDavenport_hprod_eq_area
-- name    : HeisenbergDavenport.hprod_eq_area
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:01:15.557037+00:00
-- url     : https://prove2.me/theorems/2ac7af4d-d812-5079-acb9-f645a8282ee3
-- title:
--   Hprod eq area: Exact commutator-area product formula for arbitrary finite words in `H_{p^3}`
-- statement:
--   Exact commutator-area product formula for arbitrary finite words in `H_{p^3}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HeisenbergDavenport.hprod_eq_area` from `src/lean/HeisenbergDavenport.lean` (`ARR-2026-39K6N8BVAF8MG8J9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "On the Large Davenport Constant of the Finite Heisenberg Group", AIRR.SCIENCE record ARR-2026-39K6N8BVAF8MG8J9, https://airr.science/papers/ARR-2026-39K6N8BVAF8MG8J9/ (DOI: 10.5281/zenodo.24641986) — src/lean/HeisenbergDavenport.lean#L223-L233

import Definitions.hex_db.hex_70.Def_HeisenbergDavenport_8MG8J9

open HeisenbergDavenport

theorem HeisenbergDavenport.hprod_eq_area (k : Nat) (l : List HElem) :
    hprod k l = ⟨vecXSum l, vecYSum l, centralSum l + inv2 k * areaSum l⟩ := by sorry
