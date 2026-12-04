-- Prove2me | Theorems.hex_41.hex_af.Thm_QuantumLTF_Membership_Supplement_prepend_qex_to_circuit
-- name    : QuantumLTF.Membership.Supplement.prepend_qex_to_circuit
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T17:06:39.685154+00:00
-- url     : https://prove2.me/theorems/41af225e-ff84-56c8-bd62-c3d39cf6829c
-- title:
--   Prepend one Gaussian example query to a fixed circuit with clean ancillas
-- statement:
--   Given a fixed circuit on the example register and any number of clean ancillas, prepend one forward uncontrolled query on the example register. The resulting circuit has exactly the original gate count and acts as the fixed circuit on the prescribed example ket with the ancillas still zero.
-- source:
--   Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3, Theorem 5.2, proof on PDF pp. 62–63. General circuit semantics for its initial example query.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement Classical

theorem QuantumLTF.Membership.Supplement.prepend_qex_to_circuit
    (n q a : ℕ) (V : Circuit gates12 (n*q+1+a)) :
    ∃ c : OracleCircuit gates12 (fun _ : Fin 1 => n*q+1) (n*q+1+a),
      Uncontrolled c ∧ ForwardOnly c ∧ c.queryCount 0 = 1 ∧ c.gateCount = V.size ∧
      ∀ (w : EuclideanSpace ℝ (Fin n)) (U : Matrix (Qubits (n*q+1)) (Qubits (n*q+1)) ℂ),
        IsQEX (q := q) w U →
        act (c.unitary fun _ => U) (zeroKet (n*q+1+a)) =
          act V.unitary (WithLp.toLp 2 fun z : Qubits (n*q+1+a) =>
            if ∀ i : Fin (n*q+1+a), i ∉ Set.range (Fin.castAddEmb a : Fin (n*q+1) ↪ Fin (n*q+1+a)) →
                z i = false
            then qexKet (q := q) w (z ∘ Fin.castAddEmb a) else 0) := by sorry
