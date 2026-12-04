-- Prove2me | solution 1 for ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients.card_Gn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T05:56:37.919505+00:00
-- url     : https://prove2.me/submissions/b28f8dfc-46e1-4c3b-85d2-981c30d8b703

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_f5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterDecompositionAndClassFunctionExpansion
import Definitions.hex_84.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegree
import Definitions.hex_a0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListIsCharacterAndPermInvari
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraProductListDegree
import Definitions.hex_c6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionHarishChandraInductionMul
import Definitions.hex_0f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOne
import Definitions.hex_eb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLn
import Definitions.hex_01.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightSquarefreeLabelGelfandG
import Theorems.hex_1e.hex_48.Thm_GlobalTheory_GLq_HcDeg_card_GL_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ProductIntervalSplit
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open ProductIntervalSplit.CompanionTheory ProductIntervalSplit.CompanionTheory.Member ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients
variable {g : ℕ} [Fact g.Prime]
namespace ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients
theorem _root_.solution (n : ℕ) : (Fintype.card (Gn g n) : ℂ) =
    (g : ℂ) ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.Icc 1 n, ((g : ℂ) ^ i - 1) := by
  rw [GlobalTheory.GLq.HcDeg.card_GL_C, Finset.prod_pow_eq_pow_sum, Finset.sum_range_id]
end ProductIntervalSplit.CompanionTheory.Member.UnipotentCardinalityCoefficients
