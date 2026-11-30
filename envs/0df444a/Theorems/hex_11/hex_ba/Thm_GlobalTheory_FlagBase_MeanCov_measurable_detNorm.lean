-- Prove2me | Theorems.hex_11.hex_ba.Thm_GlobalTheory_FlagBase_MeanCov_measurable_detNorm
-- name    : GlobalTheory.FlagBase.MeanCov.measurable_detNorm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:05:26.754979+00:00
-- url     : https://prove2.me/theorems/11bab9e0-1c14-526b-b0ec-957b4f82ffe4
-- title:
--   Mean Cov: measurable det Norm
-- statement:
--   The Mean Cov construction uses the measurable det Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanCovolumeFunction.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeClassMeanCovolumeFunction.lean#L61-L68

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_ec.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunction
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.MeanCov

theorem GlobalTheory.FlagBase.MeanCov.measurable_detNorm (E : Type) [Field E] [NumberField E] (j : ℕ) :
    Measurable (detNorm E j) := by sorry
