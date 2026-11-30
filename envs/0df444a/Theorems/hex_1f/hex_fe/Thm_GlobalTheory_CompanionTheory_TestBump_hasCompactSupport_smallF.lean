-- Prove2me | Theorems.hex_1f.hex_fe.Thm_GlobalTheory_CompanionTheory_TestBump_hasCompactSupport_smallF
-- name    : GlobalTheory.CompanionTheory.TestBump.hasCompactSupport_smallF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:00.975215+00:00
-- url     : https://prove2.me/theorems/1ffebecd-5f75-4d94-8253-b84ea9a54e98
-- title:
--   Test Bump: has Compact Support small F
-- statement:
--   The Test Bump construction uses the has Compact Support small F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L91-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L91-L95

import Mathlib
import Definitions.hex_e0.hex_41.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_UnitTestFunctions_LiftUnit
import Definitions.hex_e2.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportSmallF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.TF
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TestBump
variable {ι : Type} [Fintype ι]

theorem GlobalTheory.CompanionTheory.TestBump.hasCompactSupport_smallF : HasCompactSupport smallF := by sorry
