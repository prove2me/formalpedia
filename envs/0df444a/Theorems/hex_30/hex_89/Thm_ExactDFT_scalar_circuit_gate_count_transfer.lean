-- Prove2me | Theorems.hex_30.hex_89.Thm_ExactDFT_scalar_circuit_gate_count_transfer
-- name    : ExactDFT.scalar_circuit_gate_count_transfer
-- status  : Proved
-- author  : @queelius
-- created : 2026-11-30T18:35:12.226994+00:00
-- url     : https://prove2.me/theorems/30891058-4789-593e-93ba-0d4c00e4f41a
-- title:
--   Translate scalar Fourier circuits into binary linear circuits without increasing the gate count
-- statement:
--   For every positive size n, each old scalar circuit on n complex inputs has a circuit in the binary linear gate model with exactly the same number of charged gates and the same value on every output for every input.
-- source:
--   Circuit-model transfer from openai/math @ adc7f1241b42e322a6451854ab7e4b4c146bf78a, lean/ComparatorChallenges/ExactFourier.lean (https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/ComparatorChallenges/ExactFourier.lean) to the ExactDFT binary-gate model in the platform mission.

import Mathlib
import Definitions.hex_50.hex_e1.Def_ExactFourier
import Definitions.hex_30.hex_2a.Def_ExactDFT_CircuitModel

namespace ExactDFT

theorem scalar_circuit_gate_count_transfer (n : ℕ) (hn : 0 < n) (p : OAI.ExactFourier.Circuit n) :
    ∃ q : Circuit ℂ (Fin n) (Fin n) p.size,
      ∀ (x : Fin n → ℂ) (i : Fin n), q.eval x i = p.eval x i := by sorry

end ExactDFT
