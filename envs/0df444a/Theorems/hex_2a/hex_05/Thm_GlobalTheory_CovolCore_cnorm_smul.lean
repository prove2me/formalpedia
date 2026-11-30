-- Prove2me | Theorems.hex_2a.hex_05.Thm_GlobalTheory_CovolCore_cnorm_smul
-- name    : GlobalTheory.CovolCore.cnorm_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:37:25.908137+00:00
-- url     : https://prove2.me/theorems/2a0506c4-f8d7-5d96-972c-a3a8bb7bbff2
-- title:
--   Covol Core: cnorm smul
-- statement:
--   The Covol Core construction uses the cnorm smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumePerRankLeNegSlopeScaled.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CovolumePerRankLeNegSlopeScaled.lean#L47-L52

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_29.hex_47.Def_Formalism_QuotientMetricDivisors_Statement
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_c6.hex_33.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_MeasureFailsForLargeConstant
import Definitions.hex_58.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CovolumePerRankLeNegSlopeScaled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
noncomputable section
open GlobalTheory GlobalTheory.CovolCore

theorem GlobalTheory.CovolCore.cnorm_smul {ι : Type} [Fintype ι] (s : ℝ) (hs : 0 ≤ s) (u : ι → ℂ) :
    Formalism.HermitianLatticesTheory.cnorm ((s : ℂ) • u) = s * Formalism.HermitianLatticesTheory.cnorm u := by sorry
