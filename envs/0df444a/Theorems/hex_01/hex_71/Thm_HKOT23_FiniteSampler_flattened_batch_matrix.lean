-- Prove2me | Theorems.hex_01.hex_71.Thm_HKOT23_FiniteSampler_flattened_batch_matrix
-- name    : HKOT23.FiniteSampler.flattened_batch_matrix
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:25:07.658043+00:00
-- url     : https://prove2.me/theorems/0171d339-d92b-50d8-8dad-b3dc095f43a9
-- title:
--   Tensor representation on flattened sample wires
-- statement:
--   Transport the product register action to contiguous qubits and identify each single-factor action with the physical embedding.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false
set_option linter.all false

open Matrix QAlgorithms QuantumLTF.Membership HKOT23

open Classical in
theorem HKOT23.FiniteSampler.flattened_batch_matrix (m b : ℕ) :
    ∃ (E : (Fin m → Qubits b) ≃ Qubits (m*b))
      (T : (Fin m → Matrix (Qubits b) (Qubits b) ℂ) →*
         Matrix (Qubits (m*b)) (Qubits (m*b)) ℂ)
      (reg : Fin m → Fin b ↪ Fin (m*b)),
      (∀ z, E z = PureTomography.flatSamples z) ∧
      (∀ j i, reg j i = finProdFinEquiv (j,i)) ∧
      (∀ M y x, T M (E y) (E x) = ∏ j, M j (y j) (x j)) ∧
      ∀ j (M : Matrix (Qubits b) (Qubits b) ℂ),
        T (fun k => if k=j then M else 1) = embedOp M (reg j) := by sorry
