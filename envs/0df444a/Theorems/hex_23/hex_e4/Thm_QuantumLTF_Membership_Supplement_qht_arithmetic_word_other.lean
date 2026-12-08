-- Prove2me | Theorems.hex_23.hex_e4.Thm_QuantumLTF_Membership_Supplement_qht_arithmetic_word_other
-- name    : QuantumLTF.Membership.Supplement.qht_arithmetic_word_other
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T10:45:37.933277+00:00
-- url     : https://prove2.me/theorems/23e4080a-9fc9-5d5d-9207-7ce6f59827e2
-- title:
--   Certified Boolean circuits for the remaining integer word operations
-- statement:
--   Constants, negation, multiplication, nonnegative integer square root, and selection by sign each extend a Boolean circuit prefix with the specified integer output. Each extension preserves the existing wires and obeys the quadratic per-instruction gate budget.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_6b.hex_d9.Def_Section5Verified_HermiteWordCircuit
open QAlgorithms HermiteWordCircuit HermiteWordCircuit.Prefix Section5Verified.HermiteArithmetic

theorem QuantumLTF.Membership.Supplement.qht_arithmetic_word_other :
    ∀ r : ℕ, 3 ≤ r →
      (∀ a : ℤ, ∀ dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.constant a,dst⟩) ∧
      (∀ a dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.neg a,dst⟩) ∧
      (∀ a b dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.mul a b,dst⟩) ∧
      (∀ a dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.sqrt a,dst⟩) ∧
      (∀ a b c dst : ℕ, ∃ j : WordInstruction (r*2), Implements j ⟨.select a b c,dst⟩) := by sorry
