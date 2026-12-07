-- Prove2me | Theorems.hex_18.hex_a0.Thm_QuantumLTF_Membership_Supplement_probMixed_embedOp_coordinate_trace
-- name    : QuantumLTF.Membership.Supplement.probMixed_embedOp_coordinate_trace
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T01:13:29.365238+00:00
-- url     : https://prove2.me/theorems/18a07183-65b1-5446-87ed-fef36afa0c80
-- title:
--   Physical wire partial trace using both computational coordinates
-- statement:
--   Split a bitstring into the restriction to the selected wires and the restriction to their complement. Under this specific splitting, an output event on the selected wires is evaluated exactly by applying the restricted operation to the partial trace over the complementary wires.
-- source:
--   Exact circuit layout for Krivcenko, Nguyen and de Wolf, Theorems 5.6 and 5.8, arXiv:2609.40331v3.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator

set_option autoImplicit false
open QAlgorithms QuantumLTF.Membership.Supplement

open Classical in
theorem QuantumLTF.Membership.Supplement.probMixed_embedOp_coordinate_trace
    {k n : ℕ} (w : Fin k ↪ Fin n)
    (V : Matrix (Qubits k) (Qubits k) ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (E : Qubits k → Prop) :
    ∃ e : Qubits n ≃ (({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k),
      (∀ z, (e z).2 = z ∘ w) ∧
      (∀ z i, (e z).1 i = z i.1) ∧
      probMixed (embedOp V w) ρ (fun z => E (z ∘ w)) =
        probMixed V (fun i j => ∑ b : {i : Fin n // i ∉ Set.range w} → Bool,
          ρ (e.symm (b,i)) (e.symm (b,j))) E := by sorry
