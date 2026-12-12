-- Prove2me | Theorems.hex_25.hex_ab.Thm_HKOT23_FiniteSampler_seed_code_multiplexer
-- name    : HKOT23.FiniteSampler.seed_code_multiplexer
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:32.75812+00:00
-- url     : https://prove2.me/theorems/25ab4622-4934-5010-8740-27112dce8820
-- title:
--   Coherent selection by a binary seed
-- statement:
--   Compose one clean branch per binary code. Exactly one branch is active at each fixed seed, yielding its data matrix with at most the number of codes times the individual gate bound.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership Matrix

open Classical in
theorem HKOT23.FiniteSampler.seed_code_multiplexer (h s b a K : ℕ) (loc : Fin h ↪ Fin s)
    (M : Qubits h → Matrix (Qubits b) (Qubits b) ℂ)
    (D : Qubits h → Circuit gates12 (s+b+a))
    (hD : ∀ w, (D w).size ≤ K)
    (hAct : ∀ (pat : Qubits h) (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
      (D pat).unitary (Fin.append (Fin.append r' y) z)
        (Fin.append (Fin.append r x) (fun _ => false)) =
        if r'=r ∧ z=(fun _ => false)
          then (if r ∘ loc=pat then M pat else 1) y x else 0) :
    ∃ C : Circuit gates12 (s+b+a), C.size ≤ (2^h)*K ∧
      ∀ (r r' : Qubits s) (x y : Qubits b) (z : Qubits a),
        C.unitary (Fin.append (Fin.append r' y) z) (Fin.append (Fin.append r x) (fun _ => false)) =
          if r'=r ∧ z=(fun _ => false) then M (r ∘ loc) y x else 0 := by sorry
