-- Prove2me | Theorems.hex_45.hex_9d.Thm_QuantumLTF_Membership_Supplement_pack_disjoint_qubit_registers
-- name    : QuantumLTF.Membership.Supplement.pack_disjoint_qubit_registers
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:17:28.35473+00:00
-- url     : https://prove2.me/theorems/459da385-b75d-5dde-9fb0-95dce70be6d9
-- title:
--   Pack assigned bits into disjoint physical registers
-- statement:
--   Pack assigned bits into disjoint physical registers.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
open QAlgorithms

open Classical in
theorem QuantumLTF.Membership.Supplement.pack_disjoint_qubit_registers {I : Type*} (n : I → ℕ) {m : ℕ} (e : ∀ i, Fin (n i) ↪ Fin m)
    (disj : ∀ i j, i ≠ j → ∀ t, e i t ∉ Set.range (e j)) :
    ∃ pack : (∀ i, Qubits (n i)) → Qubits m,
      (∀ x i, pack x ∘ e i = x i) ∧
      (∀ x w, (∀ i, w ∉ Set.range (e i)) → pack x w = false) ∧
      ∀ y : Qubits m, (∀ w, (∀ i, w ∉ Set.range (e i)) → y w = false) →
        pack (fun i => y ∘ e i) = y := by sorry
