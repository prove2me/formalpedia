-- Prove2me | Theorems.hex_04.hex_e3.Thm_QuantumLTF_Membership_Supplement_probMixed_embedOp_partial_trace
-- name    : QuantumLTF.Membership.Supplement.probMixed_embedOp_partial_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-04T17:28:13.274635+00:00
-- url     : https://prove2.me/theorems/04e3b578-5a3a-5dd9-a4c6-9164086a8112
-- title:
--   Physical wire embedding preserves the exact marginal measurement law
-- statement:
--   An event that reads only an arbitrary selected set of wires has exactly the same probability when an operation is embedded in the full register as it does when the operation is applied to the reduced density matrix on those wires. The complementary wires may be entangled with the observed wires.
-- source:
--   Exact circuit layout for Krivcenko, Nguyen and de Wolf, Theorems 5.6 and 5.8, arXiv:2609.40331v3.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.probMixed_embedOp_partial_trace
    {k n : ℕ} (w : Fin k ↪ Fin n)
    (V : Matrix (Qubits k) (Qubits k) ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (E : Qubits k → Prop) :
    ∃ e : Qubits n ≃ (({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k),
      (∀ z, (e z).2 = z ∘ w) ∧
      probMixed (embedOp V w) ρ (fun z => E (z ∘ w)) =
        probMixed V (fun i j => ∑ b : {i : Fin n // i ∉ Set.range w} → Bool,
          ρ (e.symm (b,i)) (e.symm (b,j))) E := by sorry
