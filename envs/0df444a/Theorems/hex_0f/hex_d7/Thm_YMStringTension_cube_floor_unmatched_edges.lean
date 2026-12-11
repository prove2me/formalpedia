-- Prove2me | Theorems.hex_0f.hex_d7.Thm_YMStringTension_cube_floor_unmatched_edges
-- name    : YMStringTension.cube_floor_unmatched_edges
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T14:47:59.624739+00:00
-- url     : https://prove2.me/theorems/0fd797b2-a5b1-5ca6-8d4a-c64f6c09c54b
-- title:
--   Cube floor unmatched edges: Vacuum polymer cube floor (Theorem 4.1):
-- statement:
--   Vacuum polymer cube floor (Theorem 4.1):
--       a base plaquette `p_1` plus its 4 distinct edge-neighbors `p_2..p_5` expose 12 outer half-edges;
--       pairwise corner contacts among `p_2..p_5` absorb at most 8 half-edges, leaving at least 4
--       unmatched links requiring a 6th plaquette (`n >= 6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YMStringTension.cube_floor_unmatched_edges` from `src/lean/StringTensionCerts.lean` (`ARR-2026-40EBAXYFYK903B6R`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Plaquette Chromatic Number, Prefix-Free Surface Entropy, and Certified Volume-Uniform String-Tension Lower Bounds for d-Dimensional SU(N) Wilson Lattice Y", AIRR.SCIENCE record ARR-2026-40EBAXYFYK903B6R, https://airr.science/papers/ARR-2026-40EBAXYFYK903B6R/ (DOI: 10.5281/zenodo.24644536) — src/lean/StringTensionCerts.lean#L138-L143

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem YMStringTension.cube_floor_unmatched_edges (shared : Nat) (hshared : shared <= 4) :
    12 - 2 * shared >= 4 := by sorry
