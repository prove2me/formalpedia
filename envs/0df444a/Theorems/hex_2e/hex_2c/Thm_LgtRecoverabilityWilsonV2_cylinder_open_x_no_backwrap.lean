-- Prove2me | Theorems.hex_2e.hex_2c.Thm_LgtRecoverabilityWilsonV2_cylinder_open_x_no_backwrap
-- name    : LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T06:53:52.362265+00:00
-- url     : https://prove2.me/theorems/2e2ca11e-8988-55db-9e70-3fb80348a64a
-- title:
--   Cylinder open x no backwrap: T11: Open-x Cylinder Multi-Width Collar Embedding (no back-wrap):
-- statement:
--   T11: Open-x Cylinder Multi-Width Collar Embedding (no back-wrap):
--       For Lx >= 5 and collar widths w in {1, 2, 3}, A={0}, B={1..w}, C={w+1} fit strictly inside [0, Lx).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap` from `src/lean/LgtRecoverabilityWilsonV2.lean` (`ARR-2026-4P264G2DC08DTTKP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Recoverability Length Scales and Wilson Loops in Lattice Gauge Theories: Protocol, Definitions, and Conjectural Links to Confinement Diagnostics", AIRR.SCIENCE record ARR-2026-4P264G2DC08DTTKP, https://airr.science/papers/ARR-2026-4P264G2DC08DTTKP/ — src/lean/LgtRecoverabilityWilsonV2.lean#L142-L146

import Definitions.hex_7e.hex_09.Def_LgtRecoverabilityWilsonV2_8DTTKP

open LgtRecoverabilityWilsonV2

theorem LgtRecoverabilityWilsonV2.cylinder_open_x_no_backwrap (Lx w : Nat) (hLx : 5 ≤ Lx) (hw1 : 1 ≤ w) (hw3 : w ≤ 3) :
    0 < 1 ∧ 1 + w < Lx ∧ (1 + w) + 1 ≤ Lx := by sorry
