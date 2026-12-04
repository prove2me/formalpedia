-- Prove2me | Theorems.hex_05.hex_4f.Thm_QuantumLTF_Membership_Supplement_parallel_clean_inverse_qht
-- name    : QuantumLTF.Membership.Supplement.parallel_clean_inverse_qht
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T18:55:09.363705+00:00
-- url     : https://prove2.me/theorems/054f4e13-e62d-5cc9-9691-7d8002f747e1
-- title:
--   Circuit realization of parallel inverse Hermite coefficient transfer
-- statement:
--   Given one forward Hermite circuit whose joint-state error on every unit degree superposition is at most η/(4n), embed n reversed copies into disjoint data and workspace registers. For each data input of norm at most one, the clean low-degree amplitudes differ from the discrete Hermite overlaps by at most η/2 in Euclidean norm. The gate count is at most n times that of the forward circuit.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, Eq. (162)–(164) and clean-workspace convention, PDF p. 63.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.parallel_clean_inverse_qht
    (n q a D : ℕ) (hn : 1 ≤ n) (hD : D ≤ 2^q) (η : ℝ) (hη : 0 < η) (hη' : η < 1/2)
    (U : Circuit gates12 (q+a))
    (hU : ∀ c : Fin D → ℂ, (∑ k, ‖c k‖^2) = 1 →
      ‖act U.unitary (∑ k : Fin D, c k •
          ket (Fin.append (natToBits q k) (fun _ : Fin a => false))) -
        ∑ k : Fin D, c k • (WithLp.toLp 2 fun z : Qubits (q+a) =>
          if ∀ j : Fin a, z (Fin.natAdd q j) = false then
            discreteHermiteKet q k (z ∘ Fin.castAddEmb a) else 0)‖ ≤ η/(4*n)) :
    ∃ V : Circuit gates12 (n*q+n*a), V.size ≤ n*U.size ∧
      ∀ ψ : EuclideanSpace ℂ (Qubits (n*q)), ‖ψ‖ ≤ 1 →
        Real.sqrt (∑ α : Fin n → Fin D,
          ‖act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+n*a) =>
              if ∀ j : Fin (n*a), z (Fin.natAdd (n*q) j) = false then
                ψ (z ∘ Fin.castAddEmb (n*a)) else 0)
              (Fin.append (flatReg n q fun i => natToBits q (α i)) (fun _ : Fin (n*a) => false)) -
            inner ℂ (section5_flat_hermite_tensor n q D α) ψ‖^2) ≤ η/2 := by sorry
