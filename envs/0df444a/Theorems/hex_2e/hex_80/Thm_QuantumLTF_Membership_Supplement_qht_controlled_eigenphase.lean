-- Prove2me | Theorems.hex_2e.hex_80.Thm_QuantumLTF_Membership_Supplement_qht_controlled_eigenphase
-- name    : QuantumLTF.Membership.Supplement.qht_controlled_eigenphase
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:33:31.018729+00:00
-- url     : https://prove2.me/theorems/2e80703e-cc12-5275-b6de-262c83cb5562
-- title:
--   Controlled oscillator eigenphase with the zero-point phase removed
-- statement:
--   For times between zero and pi, a controlled elementary circuit applies the sampled Hermite degree phase on the control-one block up to exponentially small error. On the control-zero block the circuit is exactly the identity. Its gate bound is quadratic in the sample-register width.
-- source:
--   Exact phase-estimation circuit for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_f4.hex_89.Def_Section5Verified_Section5OscillatorFactors

open QAlgorithms QuantumLTF.Membership QuantumLTF.Membership.Supplement QuantumLTF.Example
open Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_controlled_eigenphase :
    ∃ B c : ℝ, 0 < B ∧ 0 < c ∧
      ∀ q : ℕ, 0 < q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi →
        ∃ (V : Matrix (Qubits q) (Qubits q) ℂ) (C : Circuit gates12 (q+1)),
          C.size ≤ 38*q^2+22*q+15 ∧
          (∀ y z : Qubits (q+1),
            C.unitary y z = if y (Fin.last q) = z (Fin.last q) then
              if y (Fin.last q) then V (Fin.init y) (Fin.init z)
              else (1 : Matrix (Qubits q) (Qubits q) ℂ) (Fin.init y) (Fin.init z)
            else 0) ∧
          ∀ k : ℕ, (k:ℝ) ≤ ((2:ℝ)^q)^(4/9:ℝ) →
            ‖act V (discreteHermiteKet q k) -
              section5_phase (-(k:ℝ)*t) • discreteHermiteKet q k‖ ≤
                B*Real.exp (-c*(2:ℝ)^q) := by sorry
