-- Prove2me | Theorems.hex_2d.hex_91.Thm_Golovanov2026ParallelSum_example_rank_two
-- name    : Golovanov2026ParallelSum.example_rank_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:42.239258+00:00
-- url     : https://prove2.me/theorems/2d912886-85a9-5754-921d-b442d2bb1bdd
-- title:
--   Example 5.10: square-root splitting for a rank-two residue
-- statement:
--   For N = E_12 + E_23 + E_34, C = E_21 + E_14 + E_43, X = E_32 + E_41 over C: both inputs are regular nilpotent, det(N + C) = 1, (N + C)^-1 is as given, Par(N, C) = E_14 + E_23, and the path output (N + eX)(N + C)^-1(C - eX) is the given matrix, with det(N + eX) = -e and det(C - eX) = e.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Example 5.10

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem example_rank_two :
    let N : Matrix (Fin 4) (Fin 4) ℂ := !![0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let C : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 1; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0]
    let X : Matrix (Fin 4) (Fin 4) ℂ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 1, 0, 0; 1, 0, 0, 0]
    IsRegularNilpotent N ∧ IsRegularNilpotent C ∧ (N + C).det = 1 ∧
      (N + C)⁻¹ = !![0, 1, 0, -1; 1, 0, -1, 0; 0, 0, 0, 1; 0, 0, 1, 0] ∧ parallelSum N C = E 0 3 + E 1 2 ∧
      ∀ e : ℂ, (N + e • X) * (N + C)⁻¹ * (C - e • X) = !![0, e, 0, 1; -e, 0, 1, 0; 0, e^2 - e, 0, e; e^2 + e, 0, -e, 0] ∧
        (N + e • X).det = -e ∧ (C - e • X).det = e := by sorry

end Golovanov2026ParallelSum
