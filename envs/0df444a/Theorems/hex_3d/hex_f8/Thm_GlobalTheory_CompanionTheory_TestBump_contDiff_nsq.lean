-- Prove2me | Theorems.hex_3d.hex_f8.Thm_GlobalTheory_CompanionTheory_TestBump_contDiff_nsq
-- name    : GlobalTheory.CompanionTheory.TestBump.contDiff_nsq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:01:57.113163+00:00
-- url     : https://prove2.me/theorems/3df80e1c-3ffc-5bb3-9b1c-7eb2ccd64e75
-- title:
--   Test Bump: cont Diff nsq
-- statement:
--   The Test Bump construction uses the cont Diff nsq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasCompactSupportSmallF.lean#L17-L18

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

theorem GlobalTheory.CompanionTheory.TestBump.contDiff_nsq {n : WithTop ℕ∞} : ContDiff ℝ n (nsq : (ι → ℂ) → ℝ) := by sorry
