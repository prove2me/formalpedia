-- Prove2me | Theorems.hex_12.hex_93.Thm_GlobalTheory_Amp_Model_ppos_coord
-- name    : GlobalTheory.Amp.Model.ppos_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:10.096476+00:00
-- url     : https://prove2.me/theorems/129336c9-65e3-5f8a-8540-4cdcc8812f8e
-- title:
--   Model: ppos coord
-- statement:
--   The Model construction uses the ppos coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L127-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L127-L150

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.Model

theorem GlobalTheory.Amp.Model.ppos_coord (p : EuclideanSpace ℂ (Fin (2 * 1 + 2 + 1))) (hp : p ∈ Ppos 2 1 z0 z1 sw xx) :
    p (0 : Fin 5) = 0 ∧ p (4 : Fin 5) = 0 := by sorry
