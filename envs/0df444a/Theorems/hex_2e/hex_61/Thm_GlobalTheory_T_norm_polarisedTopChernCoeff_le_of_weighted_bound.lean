-- Prove2me | Theorems.hex_2e.hex_61.Thm_GlobalTheory_T_norm_polarisedTopChernCoeff_le_of_weighted_bound
-- name    : GlobalTheory.T.norm_polarisedTopChernCoeff_le_of_weighted_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:08:26.317359+00:00
-- url     : https://prove2.me/theorems/2e61e01d-0fd5-52e5-b04b-599d6a15b224
-- title:
--   T: norm polarised Top Chern Coeff le of weighted bound
-- statement:
--   The T construction uses the norm polarised Top Chern Coeff le of weighted bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPolarisedTopChernCoeffLeOfWeightedBoundStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPolarisedTopChernCoeffLeOfWeightedBoundStatement.lean#L8-L9

import Mathlib
import Definitions.hex_04.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPolarisedTopChernCoeffLeOfWeightedBound
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_1d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPolarisedTopChernCoeffLeOfWeightedBoundStatement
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

theorem GlobalTheory.T.norm_polarisedTopChernCoeff_le_of_weighted_bound : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (K : Fin n → EndValuedForm11Coeffs n r) (w : Fin n → ℝ) (c : ℝ), (∀ a, 0 < w a) → (∀ i a b p q, ‖K i a b p q‖ * (w a * w b) ≤ c) → ‖mixTop K‖ ≤ (Fintype.card r : ℝ) ^ n * (n.factorial : ℝ) ^ 2 * |c| ^ n * ∏ a, (w a)⁻¹ ^ 2 := by sorry
