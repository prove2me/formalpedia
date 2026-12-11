-- Prove2me | Theorems.hex_0d.hex_d9.Thm_PathJoinMonoid_T17_triangle_C3_linear_jordan_escape
-- name    : PathJoinMonoid.T17_triangle_C3_linear_jordan_escape
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:27:47.842316+00:00
-- url     : https://prove2.me/theorems/0dd91c01-aa4e-5cfb-8481-b5e1d0b9c96e
-- title:
--   T17 triangle C3 linear jordan escape: T17: Exact Linear Jordan Cycle-Escape Theorem (C_3): π(1-join^k C_3) = ⟨k+1, k, -k, 1-k⟩ for ALL k
-- statement:
--   T17: Exact Linear Jordan Cycle-Escape Theorem (C_3): π(1-join^k C_3) = ⟨k+1, k, -k, 1-k⟩ for ALL k.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PathJoinMonoid.T17_triangle_C3_linear_jordan_escape` from `src/lean/PathJoinMonoidCert.lean` (`ARR-2026-37R6F4Q2RY8Z6TNR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Tree Collapse, Complete 13-Element Green's Eggbox Structure, and Exact Cycle-Escape Laws for 1-Joined Graph Adjacency Determinants", AIRR.SCIENCE record ARR-2026-37R6F4Q2RY8Z6TNR, https://airr.science/papers/ARR-2026-37R6F4Q2RY8Z6TNR/ (DOI: 10.5281/zenodo.24641996) — src/lean/PathJoinMonoidCert.lean#L232-L241

import Definitions.hex_96.hex_d3.Def_PathJoinMonoidCert_8Z6TNR

open PathJoinMonoid

theorem PathJoinMonoid.T17_triangle_C3_linear_jordan_escape (k : Nat) :
    mpow ⟨2, 1, -1, 0⟩ k = ⟨(k : Int) + 1, (k : Int), -(k : Int), 1 - (k : Int)⟩ := by sorry
