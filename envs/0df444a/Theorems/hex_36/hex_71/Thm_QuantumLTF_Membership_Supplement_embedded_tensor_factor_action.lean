-- Prove2me | Theorems.hex_36.hex_71.Thm_QuantumLTF_Membership_Supplement_embedded_tensor_factor_action
-- name    : QuantumLTF.Membership.Supplement.embedded_tensor_factor_action
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:16.634167+00:00
-- url     : https://prove2.me/theorems/36713e98-3e50-55c9-9376-fa10e024067a
-- title:
--   Exact action of an embedded circuit on a tensor factor
-- statement:
--   An operator acting on a physical register changes precisely the active factor of a product amplitude and leaves all dormant and zero-wire conditions intact.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Theorems.hex_21.hex_9f.Thm_QuantumLTF_Membership_Supplement_tomography_selection_action
import Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
open QAlgorithms QuantumLTF.Example Thm410Router

open Classical in
theorem QuantumLTF.Membership.Supplement.embedded_tensor_factor_action {a b m : ℕ} (e : Fin a ↪ Fin m) (d : Fin b ↪ Fin m)
    (disj : ∀ i, d i ∉ Set.range e)
    (U : Matrix (Qubits a) (Qubits a) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits a)) (α : Qubits b → ℂ) :
    let clean (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d → y i = false
    let input : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun y =>
      if clean y then ψ (y ∘ e)*α (y ∘ d) else 0
    ∀ y, act (embedOp U e) input y =
      if clean y then act U ψ (y ∘ e)*α (y ∘ d) else 0 := by sorry
