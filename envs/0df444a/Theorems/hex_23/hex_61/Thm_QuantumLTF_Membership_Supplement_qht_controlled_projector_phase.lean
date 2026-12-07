-- Prove2me | Theorems.hex_23.hex_61.Thm_QuantumLTF_Membership_Supplement_qht_controlled_projector_phase
-- name    : QuantumLTF.Membership.Supplement.qht_controlled_projector_phase
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-07T10:42:04.782908+00:00
-- url     : https://prove2.me/theorems/23616107-8080-58e2-8422-95466156d7aa
-- title:
--   Controlled sign of a computational subspace phase with clean scratch
-- statement:
--   Combine one unconditional signal-qubit phase with the phase conditioned on all work bits matching a given pattern. The exact equality circuit uncomputes its conjunction tree and costs at most twelve elementary gates per tested bit plus a constant.
-- source:
--   Hermite circuit formalization for Theorem 5.2 of Krivcenko, Nguyen and de Wolf, arXiv:2609.40331v3

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase
open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem QuantumLTF.Membership.Supplement.qht_controlled_projector_phase (L : ℕ) (pat : Qubits L) (φ : ℝ) :
    ∃ C : Circuit gates12 (L+1+L), C.size ≤ 12*(L+1)+1 ∧
      ∀ y z : Qubits (L+1+L), (∀ j : Fin L, z (Fin.natAdd (L+1) j) = false) →
        C.unitary y z = if y = z then
          section5_phase (if z ((Fin.last L).castAdd L) then
            (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then -φ else φ)
          else (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then φ else -φ))
        else 0 := by sorry
