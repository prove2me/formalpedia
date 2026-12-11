-- Prove2me | Theorems.hex_36.hex_5b.Thm_QuantumChannelDiscrimination_int_sq_nonneg
-- name    : QuantumChannelDiscrimination.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:02:49.134107+00:00
-- url     : https://prove2.me/theorems/365b7d49-8578-5bc6-9864-98cca53d6b34
-- title:
--   Int sq nonneg (ARR-2026-7RJ8VSDGKK8VJRWE)
-- statement:
--   Formalized theorem `QuantumChannelDiscrimination.int_sq_nonneg` from **Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Subset Multi-Copy Rigidity, Pauli Ceilings, and Unambiguous Separations** (`ARR-2026-7RJ8VSDGKK8VJRWE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuantumChannelDiscrimination.lean` (`ARR-2026-7RJ8VSDGKK8VJRWE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quantum Channel Discrimination Geometry: Arbitrary-Prior Amplitude-Damping Phase Transitions, Real-vs.-Complex-vs.-Entangled Covariant Hierarchies, Odd-Su", AIRR.SCIENCE record ARR-2026-7RJ8VSDGKK8VJRWE, https://airr.science/papers/ARR-2026-7RJ8VSDGKK8VJRWE/ — src/lean/QuantumChannelDiscrimination.lean#L13-L19

import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination

theorem QuantumChannelDiscrimination.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
