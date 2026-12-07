-- Prove2me | Theorems.hex_33.hex_14.Thm_QuantumLTF_Membership_Supplement_qht_controlled_position_chirp
-- name    : QuantumLTF.Membership.Supplement.qht_controlled_position_chirp
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T18:57:21.682624+00:00
-- url     : https://prove2.me/theorems/33144be5-2eb2-5c37-84fe-e4cbd6d0097a
-- title:
--   Controlled centered position chirp circuit
-- statement:
--   On a register of $q$ centered-grid bits and one final control qubit, implement the quadratic position phase when the control is one and the identity when the control is zero. This can be done exactly using at most $5q^2+q+1$ one- and two-qubit gates.
-- source:
--   Controlled oscillator simulation for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example

theorem QuantumLTF.Membership.Supplement.qht_controlled_position_chirp (q : ℕ) (t : ℝ) :
    ∃ c : Circuit gates12 (q+1), c.size ≤ 5*q^2+q+1 ∧
      c.unitary = Matrix.diagonal (fun z : Qubits (q+1) =>
        section5_phase (if z (Fin.last q) then t*(scalarGrid (Fin.init z))^2 else 0)) := by sorry
