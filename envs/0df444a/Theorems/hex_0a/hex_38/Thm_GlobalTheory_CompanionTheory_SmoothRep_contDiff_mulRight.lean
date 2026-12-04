-- Prove2me | Theorems.hex_0a.hex_38.Thm_GlobalTheory_CompanionTheory_SmoothRep_contDiff_mulRight
-- name    : GlobalTheory.CompanionTheory.SmoothRep.contDiff_mulRight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:16:52.66599+00:00
-- url     : https://prove2.me/theorems/0a387d63-2bf8-5a4a-951e-b1762302fef2
-- title:
--   Smooth Rep: cont Diff mul Right
-- statement:
--   The Smooth Rep construction uses the cont Diff mul Right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionDerivativeIsTest.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TestFunctionDerivativeIsTest.lean#L10-L20

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Definitions.hex_48.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsTestZero
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TestFunctionDerivativeIsTest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Topology Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.DiscreteSum GlobalTheory.OpTrace GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CompanionTheory.SmoothRep
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SmoothRep

theorem GlobalTheory.CompanionTheory.SmoothRep.contDiff_mulRight {E : Type} [Field E] [NumberField E] {a : ℕ} (X : Lie E a) :
    ContDiff ℝ ∞ (fun w : Lie E a => toL (Matrix.of w * Matrix.of X)) := by sorry
