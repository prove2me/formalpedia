-- Prove2me | Theorems.hex_3d.hex_be.Thm_QuantumChannelDiscrimination_pauli_qubit_universal_ceiling_three_halves
-- name    : QuantumChannelDiscrimination.pauli_qubit_universal_ceiling_three_halves
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:04:58.124809+00:00
-- url     : https://prove2.me/theorems/3dbe1c15-fb34-5434-a51f-2a457b602d6e
-- title:
--   Pauli qubit universal ceiling three halves (ARR-2026-7RJ8VSDGKK8VJRWE)
-- statement:
--   Formalized theorem `QuantumChannelDiscrimination.pauli_qubit_universal_ceiling_three_halves` from **Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Subset Multi-Copy Rigidity, Pauli Ceilings, and Unambiguous Separations** (`ARR-2026-7RJ8VSDGKK8VJRWE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L356-L363

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.pauli_qubit_universal_ceiling_three_halves (lx ly lz M : Int)
    (hx1 : -M ≤ lx) (hx2 : lx ≤ M)
    (hy1 : -M ≤ ly) (hy2 : ly ≤ M)
    (hz1 : -M ≤ lz) (hz2 : lz ≤ M) :
    iabs (lx + ly + lz) + iabs (lx - ly - lz) +
      iabs (-lx + ly - lz) + iabs (-lx - ly + lz) ≤ 6 * M := by sorry
