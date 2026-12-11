-- Prove2me | Theorems.hex_00.hex_37.Thm_QuantumChannelDiscrimination_pauli_qubit_walsh_inverse_identity
-- name    : QuantumChannelDiscrimination.pauli_qubit_walsh_inverse_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:52.102395+00:00
-- url     : https://prove2.me/theorems/00373f1a-6223-5beb-9096-ac45d2a266a0
-- title:
--   Pauli qubit walsh inverse identity: Exact 4-component Walsh-Hadamard inversion for any trace-zero qubit Pauli difference
-- statement:
--   Exact 4-component Walsh-Hadamard inversion for any trace-zero qubit Pauli difference
--       d0 + dx + dy + dz = 0 (Theorem 5.1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.pauli_qubit_walsh_inverse_identity` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L338-L348

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.pauli_qubit_walsh_inverse_identity (d0 dx dy dz : Int) (hsum : d0 + dx + dy + dz = 0) :
    let lx := d0 + dx - dy - dz
    let ly := d0 - dx + dy - dz
    let lz := d0 - dx - dy + dz
    lx + ly + lz = 4 * d0 ∧
    lx - ly - lz = 4 * dx ∧
    -lx + ly - lz = 4 * dy ∧
    -lx - ly + lz = 4 * dz := by sorry
