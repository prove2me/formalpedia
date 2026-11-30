-- Prove2me | Theorems.hex_28.hex_67.Thm_ClassicalComplexWPT_preparationUnit_zero_ne
-- name    : ClassicalComplexWPT.preparationUnit_zero_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T18:13:05.778019+00:00
-- url     : https://prove2.me/theorems/2867ff33-62ca-4a7e-b582-3b80f034c6bd
-- title:
--   Classical Complex WPT: preparation Unit zero ne
-- statement:
--   The Classical Complex WPT construction uses the preparation Unit zero ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PublicExistence.lean#L142-L149
-- source:
--   https://github.com/BochaoKong/classical-complex-wpt/blob/b4a7273fe5c9752753c52e10494097569089642d/ClassicalComplexWPT/PublicExistence.lean#L142-L149

import Definitions.hex_32.hex_d2.Def_ClassicalComplexWPT_PreparationSequences
import Definitions.hex_11.hex_b2.Def_ClassicalComplexWPT_WeightedEvaluation
import Definitions.hex_a3.hex_20.Def_ClassicalComplexWPT_L1PolynomialEvaluation
import Definitions.hex_d4.hex_0a.Def_ClassicalComplexWPT_WeightedGermEvaluation
import Definitions.hex_f7.hex_9c.Def_ClassicalComplexWPT_PublicExistence
set_option autoImplicit true
open Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000
open ClassicalComplexWPT

theorem ClassicalComplexWPT.preparationUnit_zero_ne {n : ℕ}
    (p : FormalMultilinearSeries ℂ (Ambient n) ℂ) (r : ℝ≥0)
    (hr : (r : ℝ≥0∞) < p.radius) (d : ℕ)
    (hr0 : 0 < r) (htop : originWeightedCoeffs p r hr d ≠ 0)
    (hq0 : normalizedPreparationQuotient p r hr d 0 0 = 1) :
    preparationUnit p r hr d 0 ≠ 0 := by sorry
