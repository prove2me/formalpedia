-- Prove2me | Theorems.hex_2f.hex_c4.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_cpow_ne
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.cpow_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:49.615666+00:00
-- url     : https://prove2.me/theorems/2fc43059-e309-53fd-96ac-d606990bf2a5
-- title:
--   Half Weight Unfold: cpow ne
-- statement:
--   The Half Weight Unfold construction uses the cpow ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L130-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L130-L131

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_04.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NeZeroOfRePos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperHalfPlane hiding I
open Complex CongruenceSubgroup
open scoped MatrixGroups ModularForm ComplexConjugate Real
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightUnfold

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.cpow_ne {Q : ℂ} (hQ : Q ≠ 0) (x : ℂ) : Q ^ x ≠ 0 := by sorry
