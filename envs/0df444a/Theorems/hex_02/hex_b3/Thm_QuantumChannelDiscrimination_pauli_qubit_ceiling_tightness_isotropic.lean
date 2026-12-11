-- Prove2me | Theorems.hex_02.hex_b3.Thm_QuantumChannelDiscrimination_pauli_qubit_ceiling_tightness_isotropic
-- name    : QuantumChannelDiscrimination.pauli_qubit_ceiling_tightness_isotropic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:05:04.492397+00:00
-- url     : https://prove2.me/theorems/02b3d959-0397-5a45-ba99-3e97a1e13a0e
-- title:
--   Pauli qubit ceiling tightness isotropic: Exact tightness of the 3/2 qubit Pauli ceiling on isotropic differences lx = ly = lz = M >= 0 (Theorem 5.1)
-- statement:
--   Exact tightness of the 3/2 qubit Pauli ceiling on isotropic differences lx = ly = lz = M >= 0 (Theorem 5.1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumChannelDiscrimination.pauli_qubit_ceiling_tightness_isotropic` from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L365-L370

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.pauli_qubit_ceiling_tightness_isotropic (M : Int) (hM : 0 ≤ M) :
    iabs (M + M + M) + iabs (M - M - M) +
      iabs (-M + M - M) + iabs (-M - M + M) = 6 * M := by sorry
