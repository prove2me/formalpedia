-- Prove2me | Theorems.hex_44.hex_2e.Thm_GlobalTheory_CompanionTheory_TfLoc_commute_aeval_right
-- name    : GlobalTheory.CompanionTheory.TfLoc.commute_aeval_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:23:21.847619+00:00
-- url     : https://prove2.me/theorems/442e0841-7577-587a-b3e6-f2eb35568f21
-- title:
--   Tf Loc: commute aeval right
-- statement:
--   The Tf Loc construction uses the commute aeval right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeFourthProperty.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentHeckeFourthProperty.lean#L10-L16

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_e7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentHeckeFourthProperty
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TfLoc
open PositivityTheory.Rg.Tf.Loc

theorem GlobalTheory.CompanionTheory.TfLoc.commute_aeval_right {K : Type*} [Field K] {n : ℕ} {A M : Matrix (Fin n) (Fin n) K}
    (hc : Commute A M) (p : K[X]) : Commute A (aeval M p) := by sorry
