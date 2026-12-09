-- Prove2me | Theorems.hex_31.hex_44.Thm_Z2LgtCmiV2_exact_n8_factorial_denominator
-- name    : Z2LgtCmiV2.exact_n8_factorial_denominator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:07:04.556423+00:00
-- url     : https://prove2.me/theorems/31445eb6-5e35-5faf-b356-98e3655f41dd
-- title:
--   Exact n8 factorial denominator (ARR-2026-6XR3EE53GH8E49RH)
-- statement:
--   Formalized theorem `Z2LgtCmiV2.exact_n8_factorial_denominator` from **Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices** (`ARR-2026-6XR3EE53GH8E49RH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L140-L142

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.exact_n8_factorial_denominator :
    factNat 8 = 40320 ∧ factNat 8 > 10000 := by sorry
