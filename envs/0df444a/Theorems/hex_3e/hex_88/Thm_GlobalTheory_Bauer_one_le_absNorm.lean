-- Prove2me | Theorems.hex_3e.hex_88.Thm_GlobalTheory_Bauer_one_le_absNorm
-- name    : GlobalTheory.Bauer.one_le_absNorm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:28:48.858919+00:00
-- url     : https://prove2.me/theorems/3e8810bd-c8ca-5b35-bcf2-50d0f1f42850
-- title:
--   Bauer: one le abs Norm
-- statement:
--   The Bauer construction uses the one le abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L13-L17

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer

theorem GlobalTheory.Bauer.one_le_absNorm {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ) ≤ ((Ideal.absNorm v.asIdeal : ℕ) : ℝ) := by sorry
