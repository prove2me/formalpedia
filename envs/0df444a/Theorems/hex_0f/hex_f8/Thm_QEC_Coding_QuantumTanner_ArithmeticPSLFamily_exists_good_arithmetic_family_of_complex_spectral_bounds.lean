-- Prove2me | Theorems.hex_0f.hex_f8.Thm_QEC_Coding_QuantumTanner_ArithmeticPSLFamily_exists_good_arithmetic_family_of_complex_spectral_bounds
-- name    : QEC.Coding.QuantumTanner.ArithmeticPSLFamily.exists_good_arithmetic_family_of_complex_spectral_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-07T01:03:10.213206+00:00
-- url     : https://prove2.me/theorems/0ff8a571-5911-42db-b9fc-8e3693b911e3
-- title:
--   Arithmetic PSLFamily: exists good arithmetic family of complex spectral bounds
-- statement:
--   The conditional arithmetic existence theorem. The external spectral
--   consequence of [DEL21, Claim 6.7] is stated literally for the two constructed
--   Cayley graphs, rather than as an assumption of code goodness. The generic
--   complex-to-real and operator-to-bilinear bridges are the same proved
--   interfaces used by the LPS family assembly. No rank-three/rank-four LSV
--   equivalence is applied to these rank-two groups.
--
--   The prime degree can exceed any requested bound and is fixed before the
--   single local-code draw and the cofinal extension family are selected.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/ArithmeticPSLGoodness.lean#L90-L130
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/QuantumTanner/ArithmeticPSLGoodness.lean#L90-L130

import Definitions.hex_ee.hex_f7.Def_QEC_Coding_QuantumTanner_ArithmeticPSLFamily
import Definitions.hex_bf.hex_91.Def_QEC_Coding_QuantumTanner_SpectralFamily
import Definitions.hex_51.hex_49.Def_QEC_Coding_ExpanderCodes_PrimeFieldParameters
import Definitions.hex_bc.hex_74.Def_QEC_Coding_QuantumTanner_ArithmeticPSLGoodness
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.QuantumTanner QEC.Coding.QuantumTanner.ArithmeticPSLFamily
open Classical QEC.Coding.ExpanderCodes.QuaternionGenerators QEC.Coding.SmallSetExpansion
variable (p : ℕ) [Fact p.Prime] (hOdd : 3 ≤ p)
  (epsilon : ZMod p) (hEpsilon : epsilon ≠ 0)

theorem QEC.Coding.QuantumTanner.ArithmeticPSLFamily.exists_good_arithmetic_family_of_complex_spectral_bounds
    (delta eta rho : ℝ) (hDelta : 0 < delta) (hDeltaHalf : delta < 1 / 2)
    (hEta : 0 < eta) (hEtaHalf : eta < 1 / 2)
    (hRho : 0 < rho) (hRhoHalf : rho < 1 / 2)
    (hEntropy : Real.binEntropy delta < rho * Real.log 2)
    (hRamanujan : ∀ (p : ℕ) [Fact p.Prime] (hOdd : 3 ≤ p)
      (epsilon : ZMod p) (hEpsilon : epsilon ≠ 0),
      (∀ r : ZMod p, r ^ 2 ≠ epsilon) → ∀ n : ℕ,
      HasMeanZeroComplexOperatorBound
        (squareComplex p hOdd epsilon hEpsilon n).leftCayleyGraph
        (2 * Real.sqrt ((p + 1 : ℕ) : ℝ)) ∧
      HasMeanZeroComplexOperatorBound
        (squareComplex p hOdd epsilon hEpsilon n).rightCayleyGraph
        (2 * Real.sqrt ((p + 1 : ℕ) : ℝ))) (N : ℕ) :
    ∃ (p : ℕ) (hPrime : p.Prime),
      letI : Fact p.Prime := ⟨hPrime⟩
      ∃ (hOdd : 3 ≤ p) (epsilon : ZMod p) (hEpsilon : epsilon ≠ 0),
        N ≤ p + 1 ∧ (∀ r : ZMod p, r ^ 2 ≠ epsilon) ∧
        ∃ sample : RandomLocalCodeSample (randomRowCount rho (p + 1))
          (TorusIndex epsilon) (TorusIndex epsilon),
        HasGoodSampleFamily (left p hOdd epsilon hEpsilon) (right p hOdd epsilon hEpsilon)
          (indexedLeftInverse epsilon hEpsilon) (Equiv.refl _)
          (left_injective p hOdd epsilon hEpsilon) (right_injective p hOdd epsilon hEpsilon)
          (left_inverse p hOdd epsilon hEpsilon) (right_inverse p hOdd epsilon hEpsilon)
          (total_nonconjugacy p hOdd epsilon hEpsilon) delta eta rho (p + 1) sample := by sorry
