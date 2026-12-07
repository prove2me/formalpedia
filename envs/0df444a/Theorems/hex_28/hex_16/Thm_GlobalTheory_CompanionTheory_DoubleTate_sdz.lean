-- Prove2me | Theorems.hex_28.hex_16.Thm_GlobalTheory_CompanionTheory_DoubleTate_sdz
-- name    : GlobalTheory.CompanionTheory.DoubleTate.sdz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:49.975813+00:00
-- url     : https://prove2.me/theorems/2816db7d-dd69-5d40-a8b8-23fc1d55ed94
-- title:
--   Double Tate: sdz
-- statement:
--   The Double Tate construction uses the sdz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVanishingAtZero.lean#L14-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerVanishingAtZero.lean#L14-L78

import Mathlib
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_3c.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerVanishingAtZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DoubleTate

theorem GlobalTheory.CompanionTheory.DoubleTate.sdz : SDZ := by sorry
