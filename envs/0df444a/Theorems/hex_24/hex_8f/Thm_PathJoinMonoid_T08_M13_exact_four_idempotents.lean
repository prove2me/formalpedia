-- Prove2me | Theorems.hex_24.hex_8f.Thm_PathJoinMonoid_T08_M13_exact_four_idempotents
-- name    : PathJoinMonoid.T08_M13_exact_four_idempotents
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:26:54.646766+00:00
-- url     : https://prove2.me/theorems/248ffd68-6b5a-521f-b0e5-2ed039758b5f
-- title:
--   T08 M13 exact four idempotents: T08: Exact idempotent classification of M_13: precisely 4 idempotents {I2, E11, E22, 0}
-- statement:
--   T08: Exact idempotent classification of M_13: precisely 4 idempotents {I2, E11, E22, 0}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T08_M13_exact_four_idempotents` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L137-L141

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T08_M13_exact_four_idempotents :
    (M13.filter (fun x => mul x x == x)) =
      [⟨1, 0, 0, 1⟩, ⟨1, 0, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩] := by sorry
