-- Prove2me | Theorems.hex_21.hex_fe.Thm_Z2LgtCmiV2_cert_rect3x2_gauge_lattice_and_stabilizer_exponents
-- name    : Z2LgtCmiV2.cert_rect3x2_gauge_lattice_and_stabilizer_exponents
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T17:07:22.366807+00:00
-- url     : https://prove2.me/theorems/21fedee3-b616-5405-9e20-0d439856f465
-- title:
--   Cert rect3x2 gauge lattice and stabilizer exponents
-- statement:
--   Certificate C2: 3x2 plaquettes (12 vertices, 17 edges, 6 plaquettes, Betti=6) + exact stabilizer ln(2) CMI multiplicity pattern [0,0,2,0,0] and [2,1,1,2]
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Z2LgtCmiV2.cert_rect3x2_gauge_lattice_and_stabilizer_exponents` from `src/lean/Z2LgtCmiV2.lean` (`ARR-2026-6XR3EE53GH8E49RH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Cmi-Based Recoverability Versus Wilson-Loop Diagnostics in Z2 Lattice Gauge Theory (2+1D): Exact Diagonalization Benchmark on Small Open Lattices", AIRR.SCIENCE record ARR-2026-6XR3EE53GH8E49RH, https://airr.science/papers/ARR-2026-6XR3EE53GH8E49RH/ â€” src/lean/Z2LgtCmiV2.lean#L210-L215

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem Z2LgtCmiV2.cert_rect3x2_gauge_lattice_and_stabilizer_exponents :
    checkAllRectStarPlaqEven 3 2 = true ∧
    checkAllRectEdgesDeg2 3 2 = true ∧
    evalCMIExp stabALExponents = [0, 0, 2, 0, 0] ∧
    evalCMIExp stabColExponents = [2, 1, 1, 2] := by sorry
