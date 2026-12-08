-- Prove2me | Theorems.hex_1d.hex_64.Thm_QuantumLTF_Membership_Supplement_qht_fixed_point_threshold_accuracy
-- name    : QuantumLTF.Membership.Supplement.qht_fixed_point_threshold_accuracy
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:25:45.28374+00:00
-- url     : https://prove2.me/theorems/1d649dd2-68f3-597d-be5d-8aedbe93fa33
-- title:
--   Uniform accuracy of the fixed-point Hermite threshold
-- statement:
--   There are affine choices of fractional word precision and Taylor length in the grid-register length. With these choices, the integer threshold has the specified range and its normalized signed mean approximates the scaled Hermite amplitude to the required uniform error.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_76.hex_72.Def_Section5Verified_HermiteFixedPointProfile
import Definitions.hex_68.hex_65.Def_Section5Verified_HermiteArithmetic
open QAlgorithms QuantumLTF.Example Section5Verified.HermiteProposal Section5Verified.HermiteArithmetic HermiteIntegerEvaluator

theorem QuantumLTF.Membership.Supplement.qht_fixed_point_threshold_accuracy (K : ℕ) (B η γ : ℝ)
    (hB : 0 < B) (hη : 0 < η) (hγ : 0 < γ) (hγB : γ ≤ 1/(10*B))
    (hProfile : ∀ k x, |bulkProfile K k x| ≤ B/Real.sqrt (Real.sqrt (bulkLambda k))) :
    ∃ (L a b c e F : ℕ), ∀ q : ℕ, 4 ≤ q →
      let N := 4*(a*q+b)
      let n := L+N
      let p := c*q+e
      let C := constants q p n K γ
      2 ≤ p ∧ n ≤ F*(q+1) ∧ 8 ≤ n ∧ (scale p:ℝ)⁻¹ ≤ 1/100 ∧
        ∀ (k : ℕ) (z : Qubits q), k+1 ≤ 2^(q-4) →
          let w := (q+(k+1).log2)/2+2
          let T := threshold K q p C k (bitsValue z)
          T ≤ 2^p ∧
          |2*(T:ℝ)/(2:ℝ)^p-1-
              Real.sqrt ((2:ℝ)^w*gridSpacing (2^q))*(γ*bulkProfile K k (scalarGrid z))| ≤
             γ*η*((2:ℝ)^q)⁻¹ := by sorry
