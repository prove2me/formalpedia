-- Prove2me | Theorems.hex_0d.hex_99.Thm_VariationalFreeEnergyCerts_mul_two_comm_pure
-- name    : VariationalFreeEnergyCerts.mul_two_comm_pure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T23:35:46.042399+00:00
-- url     : https://prove2.me/theorems/0d99c8f5-c1c9-5c40-a48f-5cc5fd258656
-- title:
--   Mul two comm pure (ARR-2026-784X6XTEQS9EQ96Z)
-- statement:
--   Formalized theorem `VariationalFreeEnergyCerts.mul_two_comm_pure` from **Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-Dimensional Lattice Yang-Mills Theory** (`ARR-2026-784X6XTEQS9EQ96Z`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/VariationalFreeEnergyCerts.lean` (`ARR-2026-784X6XTEQS9EQ96Z`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean#L60-L64

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem VariationalFreeEnergyCerts.mul_two_comm_pure (n : Nat) : n * 2 = 2 * n := by sorry
