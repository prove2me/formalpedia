-- Prove2me | Theorems.hex_21.hex_48.Thm_GlobalTheory_HSShort_ChooseCols_avoid
-- name    : GlobalTheory.HSShort.ChooseCols.avoid
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T19:06:57.16189+00:00
-- url     : https://prove2.me/theorems/2148d809-a058-56ed-aae2-72520cdd5aeb
-- title:
--   Choose Cols: avoid
-- statement:
--   The Choose Cols construction uses the avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShortColumnsDetNeZeroHilbertSamuel.lean#L20-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsShortColumnsDetNeZeroHilbertSamuel.lean#L20-L40

import Mathlib
import Definitions.hex_d8.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HermSysHypOneLeLambdaZero
import Definitions.hex_a0.hex_1b.Def_ReciprocityTheory_SemistableReduction_TorusL2CauchyInequality
import Definitions.hex_bb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMultiplicationFlatColumnsEvalStatement
import Definitions.hex_25.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentOfFiltrationSymbolDetNeZeroStatement
import Definitions.hex_48.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymbolsOfEvaluatedColumnsHermitianMultSystemStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankDeepestFiltrationStepEqRationalStatement
import Definitions.hex_73.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockWordOfTypeProdStatement
import Definitions.hex_99.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExchangeIndependentCompletionStatement
import Definitions.hex_86.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisChoiceDetNeZeroStatement
import Definitions.hex_b0.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockSymbolMatrixNeZeroStatement
import Definitions.hex_f4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetColumnsNeZeroOfPointValuesIndependentStatement
import Definitions.hex_5e.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsShortColumnsDetNeZeroHilbertSamuel
import Theorems.hex_00.hex_c2.Thm_GlobalTheory_HSChoice_Check_avoid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial ReciprocityTheory.MultiplicativeHeights ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.Adelic GlobalTheory.HermTools GlobalTheory.HilbertSamuel GlobalTheory.HSChoice GlobalTheory.HSShort
set_option autoImplicit false
open GlobalTheory GlobalTheory.HSShort GlobalTheory.HSShort.ChooseCols

theorem GlobalTheory.HSShort.ChooseCols.avoid : ∀ (E : Type) [Field E] [Infinite E] (N δ : ℕ) (y : Fin δ → Fin N → E), (∀ p, y p ≠ 0) →
    ∃ l : Fin N → E, ∀ p, ∑ k, l k * y p k ≠ 0 := by sorry
