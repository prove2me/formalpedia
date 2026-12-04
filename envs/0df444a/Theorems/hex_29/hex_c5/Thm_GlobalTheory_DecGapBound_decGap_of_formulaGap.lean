-- Prove2me | Theorems.hex_29.hex_c5.Thm_GlobalTheory_DecGapBound_decGap_of_formulaGap
-- name    : GlobalTheory.DecGapBound.decGap_of_formulaGap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:08:55.259333+00:00
-- url     : https://prove2.me/theorems/29c593f7-65c9-5f79-a779-ca2426207335
-- title:
--   Dec Gap Bound: dec Gap of formula Gap
-- statement:
--   The Dec Gap Bound construction uses the dec Gap of formula Gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestKTypeDecayGapOfCompressionFormulaGap.lean#L11-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LowestKTypeDecayGapOfCompressionFormulaGap.lean#L11-L32

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_b9.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DecGapOfFormula
import Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeDecayGapOfCompressionFormulaGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
open GlobalTheory GlobalTheory.DecGapBound

theorem GlobalTheory.DecGapBound.decGap_of_formulaGap : FormulaGap → DecGap := by sorry
