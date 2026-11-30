-- Prove2me | Theorems.hex_0c.hex_2c.Thm_PvsNP_cube_exists_many_external_neighbors
-- name    : PvsNP.cube_exists_many_external_neighbors
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:09:26.086458+00:00
-- url     : https://prove2.me/theorems/0c2c5f1b-a012-40eb-8af0-e93d82a146f3
-- title:
--   A nonempty Boolean cube subset has a vertex with many external neighbors
-- statement:
--   In an n-dimensional Boolean cube, any nonempty finite set S contains a vertex with at least n minus the floor of the binary logarithm of |S| distinct neighbors outside S. Neighbors are obtained by flipping exactly one coordinate.
-- source:
--   Simon’s hypercube degree bound, used for local reductions from exact MCSP to a distance promise.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.cube_exists_many_external_neighbors (n : ℕ) (vertices : Finset (Fin n → Bool))
    (nonempty : vertices.Nonempty) :
    ∃ x ∈ vertices, n - Nat.log 2 vertices.card ≤
      ((Finset.univ.filter fun i => ((fun i : Fin n => Function.update x i (!x i)) i) ∉ vertices).image (fun i : Fin n => Function.update x i (!x i))).card := by sorry
