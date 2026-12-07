-- Prove2me | Theorems.hex_12.hex_17.Thm_GlobalTheory_CompanionTheory_WeilSplit_SplitAdditiveCharacter_sPsi
-- name    : GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter.sPsi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:23.153478+00:00
-- url     : https://prove2.me/theorems/12174739-dc78-5844-a7dd-f4e96529a767
-- title:
--   Split Additive Character: s Psi
-- statement:
--   The Split Additive Character construction uses the s Psi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitAdditiveCharacterHypothesis.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitAdditiveCharacterHypothesis.lean#L9-L11

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_5e.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilWhittakerLeftUnipotent
import Definitions.hex_5c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitAdditiveCharacterHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSplit GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter

theorem GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter.sPsi : Ad3.K.GL2LocalData.SPsi := by sorry
