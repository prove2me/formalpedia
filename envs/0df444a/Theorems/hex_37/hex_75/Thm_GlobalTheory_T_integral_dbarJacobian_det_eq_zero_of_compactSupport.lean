-- Prove2me | Theorems.hex_37.hex_75.Thm_GlobalTheory_T_integral_dbarJacobian_det_eq_zero_of_compactSupport
-- name    : GlobalTheory.T.integral_dbarJacobian_det_eq_zero_of_compactSupport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:45:55.855265+00:00
-- url     : https://prove2.me/theorems/37751d36-b443-5798-a875-45adf76e4330
-- title:
--   T: integral dbar Jacobian det eq zero of compact Support
-- statement:
--   The T construction uses the integral dbar Jacobian det eq zero of compact Support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarJacobianDetEqZeroOfCompactSupportStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralDbarJacobianDetEqZeroOfCompactSupportStatement.lean#L8-L9

import Mathlib
import Definitions.hex_56.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupport
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_70.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDbarJacobianDetEqZeroOfCompactSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_dbarJacobian_det_eq_zero_of_compactSupport : ∀ {n : ℕ} (U K : Set (V n)) (f : Fin n → V n → ℂ) (j : Fin n), IsOpen U → IsCompact K → K ⊆ U → (∀ i, ContDiffOn ℝ 2 (f i) U) → (∀ v ∈ U, v ∉ K → f j v = 0) → ∫ v in U, (Matrix.of fun i b => dbar (f i) v (coordVec b)).det = 0 := by sorry
