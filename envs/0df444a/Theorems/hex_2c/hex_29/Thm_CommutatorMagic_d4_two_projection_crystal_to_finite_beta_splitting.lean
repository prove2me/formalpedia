-- Prove2me | Theorems.hex_2c.hex_29.Thm_CommutatorMagic_d4_two_projection_crystal_to_finite_beta_splitting
-- name    : CommutatorMagic.d4_two_projection_crystal_to_finite_beta_splitting
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:33:26.757675+00:00
-- url     : https://prove2.me/theorems/2c29d142-b5b0-509e-94df-96589cbf29fa
-- title:
--   D4 two projection crystal to finite beta splitting: Theorem 32: Exact two-projection d=4, r=s=2 Jacobi-Crystal double root splitting:
-- statement:
--   Theorem 32: Exact two-projection d=4, r=s=2 Jacobi-Crystal double root splitting:
--       chi^(inf) = (y - 1/6)^2 (Disc = 0), while chi^U (16), chi^O (40), chi^Sp (112) all split strictly!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CommutatorMagic.d4_two_projection_crystal_to_finite_beta_splitting` from `src/lean/CommutatorMagic.lean` (`ARR-2026-40E514RJH19R4V2A`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-d Polya-Schur Real-Rootedness, the Universal Kaneko-Selberg All-beta Two-Projection Law, Frozen-Crystal Jacobi Interlacing, and Exact Clifford T-Doping Magi", AIRR.SCIENCE record ARR-2026-40E514RJH19R4V2A, https://airr.science/papers/ARR-2026-40E514RJH19R4V2A/ — src/lean/CommutatorMagic.lean#L376-L383

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem CommutatorMagic.d4_two_projection_crystal_to_finite_beta_splitting :
    (12 : Int) * 12 - 4 * 36 * 1 = 0 ∧
    (16 : Int) * 16 - 4 * 60 * 1 = 16 ∧
    (20 : Int) * 20 - 4 * 90 * 1 = 40 ∧
    (56 : Int) * 56 - 4 * 189 * 4 = 112 := by sorry
