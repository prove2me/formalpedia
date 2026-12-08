-- Prove2me | Theorems.hex_0a.hex_8a.Thm_QuantumLTF_Membership_Supplement_qht_execute_fixed_point_threshold
-- name    : QuantumLTF.Membership.Supplement.qht_execute_fixed_point_threshold
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:25:44.850484+00:00
-- url     : https://prove2.me/theorems/0a8a8493-b441-55ad-88df-01366470a3f6
-- title:
--   Exact finite-word execution of the Hermite threshold comparison
-- statement:
--   For fixed affine bounds on precision and Taylor length, a single straight-line integer program evaluates the comparison between the auxiliary coin integer and the prescribed fixed-point threshold for each legal degree and sample. Its word width and number of instructions are linear in the grid-register length.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

theorem QuantumLTF.Membership.Supplement.qht_execute_fixed_point_threshold :
    ∀ (K A B F : ℕ) (γ : ℝ), 0 < γ →
      ∃ (W M : ℕ), ∀ q p n : ℕ, 4 ≤ q → 8 ≤ n → 2 ≤ p → (scale p:ℝ)⁻¹ ≤ 1/100 →
        p ≤ A*q+B → n ≤ F*(q+1) →
        ∃ (r : ℕ) (code : List Instruction) (out : ℕ),
          3 ≤ r ∧ q ≤ r*2 ∧ p ≤ r*2 ∧ r*2+1 ≤ W*(q+1) ∧ code.length ≤ M*(q+1) ∧
          ∀ (k : ℕ) (z : Qubits q) (coins : Qubits p), k+1 ≤ 2^(q-4) →
            let u := initial k z coins
            safe (r*2) u code ∧ run u code out =
              if threshold K q p (constants q p n K γ) k (bitsValue z) ≤ bitsValue coins then 1 else 0 := by sorry
