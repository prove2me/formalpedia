-- Prove2me | Theorems.hex_2c.hex_3f.Thm_QuantumLTF_Membership_Supplement_qht_portable_threshold_trace_length
-- name    : QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_length
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-08T12:55:35.890106+00:00
-- url     : https://prove2.me/theorems/2c3f02ba-b5d9-5191-a94d-de8051d36ea8
-- title:
--   Linear instruction count of the compiled Hermite threshold
-- statement:
--   The explicit straight-line program has an instruction count linear in the sample width when the number of Taylor coefficients is linear. The count includes the tag and coefficient lookups, both profile branches, and the final coin comparison.
-- source:
--   Jain et al., Efficient Quantum Hermite Transform, https://arxiv.org/abs/2510.04929, proof of Lemma 23

import Definitions.hex_25.hex_3d.Def_Section5Verified_HermitePortableTrace
open QAlgorithms QuantumLTF.Example HermiteIntegerEvaluator Section5Verified.HermiteArithmetic HermiteArithmeticTrace

theorem QuantumLTF.Membership.Supplement.qht_portable_threshold_trace_length :
  ∀ (r K q p n F : ℕ) (γ : ℝ) (hr : 3 ≤ r), n ≤ F*(q+1) →
    (trace r K q p hr (constants q p n K γ)).2.code.length ≤
      (277+5*K*(K+1)+4*(K+1)+16*F)*(q+1) := by sorry
