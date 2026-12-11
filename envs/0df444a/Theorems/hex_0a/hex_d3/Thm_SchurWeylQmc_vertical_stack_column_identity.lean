-- Prove2me | Theorems.hex_0a.hex_d3.Thm_SchurWeylQmc_vertical_stack_column_identity
-- name    : SchurWeylQmc.vertical_stack_column_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:57.652054+00:00
-- url     : https://prove2.me/theorems/0ad3e704-7bb4-5b1e-bc09-dee095226ea1
-- title:
--   Vertical stack column identity: Exact vertical-stack column-inner-product identity (2-part version):
-- statement:
--   Exact vertical-stack column-inner-product identity (2-part version):
--       for any column heights `u, v`, `C(u + v, 2) - C(u, 2) - C(v, 2) = u * v` (cleared by 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.vertical_stack_column_identity` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L384-L388

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.vertical_stack_column_identity (u v : Int) :
    (u + v) * (u + v - 1) - u * (u - 1) - v * (v - 1) = 2 * u * v := by sorry
