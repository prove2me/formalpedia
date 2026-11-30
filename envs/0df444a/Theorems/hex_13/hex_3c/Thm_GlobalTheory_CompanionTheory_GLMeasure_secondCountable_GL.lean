-- Prove2me | Theorems.hex_13.hex_3c.Thm_GlobalTheory_CompanionTheory_GLMeasure_secondCountable_GL
-- name    : GlobalTheory.CompanionTheory.GLMeasure.secondCountable_GL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:44:30.099132+00:00
-- url     : https://prove2.me/theorems/133ccd87-4322-5192-a92b-5cbc59440e7e
-- title:
--   GLMeasure: second Countable GL
-- statement:
--   The GLMeasure construction uses the second Countable GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableT2LocalField.lean#L22-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondCountableT2LocalField.lean#L22-L29

import Mathlib
import Definitions.hex_df.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_TwistClassAssociation_TwClassUnique
import Definitions.hex_d1.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableT2LocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLMeasure
open ValuativeRel

theorem GlobalTheory.CompanionTheory.GLMeasure.secondCountable_GL (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (n : ℕ) : SecondCountableTopology (GL (Fin n) k) := by sorry
