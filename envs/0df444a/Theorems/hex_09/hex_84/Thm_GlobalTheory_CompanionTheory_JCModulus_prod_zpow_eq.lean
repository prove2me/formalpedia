-- Prove2me | Theorems.hex_09.hex_84.Thm_GlobalTheory_CompanionTheory_JCModulus_prod_zpow_eq
-- name    : GlobalTheory.CompanionTheory.JCModulus.prod_zpow_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:50:57.636318+00:00
-- url     : https://prove2.me/theorems/09841b94-9ee8-43a1-9299-b7edfab871be
-- title:
--   JCModulus: prod zpow eq
-- statement:
--   The JCModulus construction uses the prod zpow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusContractingBlockLtOne.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ModulusContractingBlockLtOne.lean#L10-L15

import Mathlib
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormalizedAbsCharacterization
import Definitions.hex_e9.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusContractingBlockLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JCModulus

theorem GlobalTheory.CompanionTheory.JCModulus.prod_zpow_eq {ι : Type*} {x : ℝ} (hx : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ a ∈ s, x ^ f a = x ^ ∑ a ∈ s, f a := by sorry
