-- Prove2me | Theorems.hex_2a.hex_a8.Thm_Golovanov2026ParallelSum_normal_form_computations
-- name    : Golovanov2026ParallelSum.normal_form_computations
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:45:55.797585+00:00
-- url     : https://prove2.me/theorems/2aa8d720-0fb2-5146-89a9-38967c728cb3
-- title:
--   Lemma 4.5: computations for the simultaneous normal form
-- statement:
--   For N = E_12 + E_23 and C = u E_12 + v E_31 + w E_32 with u v (1 + u) != 0: det(N + C) = v(1 + u), the inverse is beta as given, Par(N, C) = (u/(1+u)) E_12, adj N = E_13, adj C = uv E_32, 3 - 2 tr(N beta) = (u - 1)/(u + 1), tr beta = -w/(v(1+u)) and det beta = 1/(v(1+u)).
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Lemma 4.5

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem normal_form_computations {F : Type*} [Field F] (u v w : F) (h : u * v * (1 + u) ≠ 0) :
    let N : Matrix (Fin 3) (Fin 3) F := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
    let C : Matrix (Fin 3) (Fin 3) F := !![0, u, 0; 0, 0, 0; v, w, 0]
    let β : Matrix (Fin 3) (Fin 3) F :=
      !![-w / (v * (1 + u)), 0, 1 / v; 1 / (1 + u), 0, 0; 0, 1, 0]
    N ^ 3 = 0 ∧ C ^ 3 = 0 ∧ (N + C).det = v * (1 + u) ∧ (N + C)⁻¹ = β ∧
      parallelSum N C = (u / (1 + u)) • E 0 1 ∧ adjugate N = E 0 2 ∧
      adjugate C = (u * v) • E 2 1 ∧ 3 - 2 * (N * β).trace = (u - 1) / (u + 1) ∧
      β.trace = -w / (v * (1 + u)) ∧ β.det = 1 / (v * (1 + u)) := by sorry

end Golovanov2026ParallelSum
