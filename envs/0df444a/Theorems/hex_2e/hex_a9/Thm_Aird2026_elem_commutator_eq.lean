-- Prove2me | Theorems.hex_2e.hex_a9.Thm_Aird2026_elem_commutator_eq
-- name    : Aird2026.elem_commutator_eq
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:14:19.241605+00:00
-- url     : https://prove2.me/theorems/2ea918b6-1457-5490-99ca-4c2575f11e24
-- title:
--   Equation (1): [E_ij(a), E_jk(b)] = E_ik(ab)
-- statement:
--   For distinct indices i, j, k and a, b in Z_m: E_ij(a) E_jk(b) E_ij(-a) E_jk(-b) = E_ik(ab).
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Section 2, equation (1)

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem elem_commutator_eq (n m : ℕ) (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (a b : ZMod m) :
    elem n m i j a * elem n m j k b * elem n m i j (-a) * elem n m j k (-b) =
      elem n m i k (a * b) := by
  sorry

end Aird2026
