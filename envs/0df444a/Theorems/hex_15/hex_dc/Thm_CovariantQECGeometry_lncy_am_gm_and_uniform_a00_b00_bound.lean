-- Prove2me | Theorems.hex_15.hex_dc.Thm_CovariantQECGeometry_lncy_am_gm_and_uniform_a00_b00_bound
-- name    : CovariantQECGeometry.lncy_am_gm_and_uniform_a00_b00_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:51:15.514406+00:00
-- url     : https://prove2.me/theorems/15dc56ad-9691-5baf-8e54-57eede585010
-- title:
--   Lncy am gm and uniform a00 b00 bound: 15. Exact AM-GM bound and uniform non-asymptotic block-trace bound for (a00 + b00)/2:
-- statement:
--   15. Exact AM-GM bound and uniform non-asymptotic block-trace bound for (a00 + b00)/2:
--       (u + v)^2 <= 2*(u^2 + v^2) and (d^2 + (d-g)^2)^2 = 4*d^2*(d^2 - 2*d*g + 2*g^2) - g^3*(4*d - g)
--       with strictly positive remainder g^3*(4*d - g) > 0 for all 0 < g < d.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CovariantQECGeometry.lncy_am_gm_and_uniform_a00_b00_bound` from `src/lean/CovariantQECGeometry.lean` (`ARR-2026-79JHQ5H88Q9BFTV5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Covariant Quantum Error-Correction and Approximate Knill-Laflamme Geometry", AIRR.SCIENCE record ARR-2026-79JHQ5H88Q9BFTV5, https://airr.science/papers/ARR-2026-79JHQ5H88Q9BFTV5/ — src/lean/CovariantQECGeometry.lean#L341-L353

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5

open CovariantQECGeometry

theorem CovariantQECGeometry.lncy_am_gm_and_uniform_a00_b00_bound (u v g d : Int) (hg : 0 < g) (hgd : g < d) :
    2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2
    ∧ 0 ≤ (u - v) ^ 2
    ∧ (d ^ 2 + (d - g) ^ 2) ^ 2 = 4 * d ^ 2 * (d ^ 2 - 2 * d * g + 2 * g ^ 2) - g ^ 3 * (4 * d - g)
    ∧ 0 < g ^ 3 * (4 * d - g) := by sorry
