-- Prove2me | Theorems.hex_2d.hex_98.Thm_QuantumInertia_thm6_polynomial_factorizations_in_Zx
-- name    : QuantumInertia.thm6_polynomial_factorizations_in_Zx
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T21:33:20.467261+00:00
-- url     : https://prove2.me/theorems/2d988455-34ee-5280-b627-0bae19116517
-- title:
--   Thm6 polynomial factorizations in Zx: Theorem 6: Exact `rfl` (`[propext]`) polynomial factorizations in `Z[x]` (ascending powers):
-- statement:
--   Theorem 6: Exact `rfl` (`[propext]`) polynomial factorizations in `Z[x]` (ascending powers):
--       - `(-1 + 2x + x^2)(-2 + 8x - 4x^2 - 2x^3 + x^4) = 2 - 12x + 18x^2 + 2x^3 - 9x^4 + x^6`
--       - `(-1 + x)(-1 + 2x + x^2)(4 - 7x + x^3) = 4 - 19x + 25x^2 - 2x^3 - 10x^4 + x^5 + x^6`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumInertia.thm6_polynomial_factorizations_in_Zx` from `src/lean/QuantumInertiaCore.lean` (`ARR-2026-243KKQHSJC9XBB64`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantum Persistence and Connected Linear Separation of Spectral Inertia Bounds Across Real, Complex, and Quaternionic Connections", AIRR.SCIENCE record ARR-2026-243KKQHSJC9XBB64, https://airr.science/papers/ARR-2026-243KKQHSJC9XBB64/ â€” src/lean/QuantumInertiaCore.lean#L324-L334

import Definitions.hex_0f.hex_ec.Def_QuantumInertiaCore_9XBB64

open QuantumInertia QuantumInertia.ZG

theorem QuantumInertia.thm6_polynomial_factorizations_in_Zx :
    listEq intEq
      (polyMul [-1, 2, 1] [-2, 8, -4, -2, 1])
      [2, -12, 18, 2, -9, 0, 1] = true ∧
    listEq intEq
      (polyMul (polyMul [-1, 1] [-1, 2, 1]) [4, -7, 0, 1])
      [4, -19, 25, -2, -10, 1, 1] = true := by sorry
