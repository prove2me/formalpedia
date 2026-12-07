-- Prove2me | Theorems.hex_3a.hex_ef.Thm_QuantumLTF_Membership_Supplement_qht_sample_clock_swap
-- name    : QuantumLTF.Membership.Supplement.qht_sample_clock_swap
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T21:32:34.565394+00:00
-- url     : https://prove2.me/theorems/3aef8f9a-ad8f-44da-a53c-11a6b3d8e739
-- title:
--   Swap the Hermite sample and clock registers while preserving work wires
-- statement:
--   The two adjacent registers of equal width can be exchanged exactly by an elementary circuit with gate count at most the sum of their widths. Every work bit keeps its position.
-- source:
--   Exact phase-estimation circuit for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_sample_clock_swap (q a : ℕ) :
    ∃ C : Circuit gates12 (q+(q+a)), C.size ≤ 2*q ∧
      ∀ (x u : Qubits q) (w : Qubits a),
        act C.unitary (ket (Fin.append x (Fin.append u w))) =
          ket (Fin.append u (Fin.append x w)) := by sorry
