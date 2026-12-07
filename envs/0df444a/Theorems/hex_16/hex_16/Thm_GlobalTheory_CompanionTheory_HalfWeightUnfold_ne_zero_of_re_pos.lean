-- Prove2me | Theorems.hex_16.hex_16.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_ne_zero_of_re_pos
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.ne_zero_of_re_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:00.014162+00:00
-- url     : https://prove2.me/theorems/1616323f-eb17-5fb5-a878-1225ff73d76d
-- title:
--   Half Weight Unfold: ne zero of re pos
-- statement:
--   The Half Weight Unfold construction uses the ne zero of re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L18-L20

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.ne_zero_of_re_pos {p : ℂ} (hp : 0 < p.re) : p ≠ 0 := by sorry
