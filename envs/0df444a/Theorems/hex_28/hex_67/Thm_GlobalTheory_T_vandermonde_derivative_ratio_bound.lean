-- Prove2me | Theorems.hex_28.hex_67.Thm_GlobalTheory_T_vandermonde_derivative_ratio_bound
-- name    : GlobalTheory.T.vandermonde_derivative_ratio_bound
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:32:48.210351+00:00
-- url     : https://prove2.me/theorems/2867658f-68a3-4acc-a138-2eeefb55cafa
-- title:
--   T: vandermonde derivative ratio bound
-- statement:
--   The T construction uses the vandermonde derivative ratio bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VandermondeDerivativeRatioBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vandermonde_derivative_ratio_bound : ∀ (N n : ℕ) (v : Fin N → ℝ) (i : Fin N) (g : ℝ), 0 < g → (∀ a b, a ≠ b → v a ≠ v b) → (∀ a, a ≠ i → g ≤ |v i - v a|) → |eval v ((pderiv i)^[n] (detE (rho N))) / eval v (detE (rho N))| ≤ ((N : ℝ) / g) ^ n := by sorry
