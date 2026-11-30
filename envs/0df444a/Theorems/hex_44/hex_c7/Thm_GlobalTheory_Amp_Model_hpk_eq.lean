-- Prove2me | Theorems.hex_44.hex_c7.Thm_GlobalTheory_Amp_Model_hpk_eq
-- name    : GlobalTheory.Amp.Model.hpk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:06:13.891545+00:00
-- url     : https://prove2.me/theorems/44c7bf51-8e18-4006-a659-4b9fabe75248
-- title:
--   Model: hpk eq
-- statement:
--   The Model construction uses the hpk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean#L22-L24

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

theorem GlobalTheory.Amp.Model.hpk_eq : Hpk 2 1 = (!![0,0,0,0,1; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,-1,0; 1,0,0,0,0] : Matrix (Fin 5) (Fin 5) ℂ) := by sorry
