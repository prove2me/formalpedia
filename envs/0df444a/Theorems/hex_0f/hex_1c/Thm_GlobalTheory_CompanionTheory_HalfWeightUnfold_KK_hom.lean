-- Prove2me | Theorems.hex_0f.hex_1c.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_KK_hom
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.KK_hom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:50.202085+00:00
-- url     : https://prove2.me/theorems/0f1c00a6-3f80-5eef-808d-3751430737f4
-- title:
--   Half Weight Unfold: KK hom
-- statement:
--   The Half Weight Unfold construction uses the KK hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L82-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L82-L101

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.KK_hom (α β : ℂ) {r : ℝ} (hr : 0 < r) {y : ℝ} (hy : 0 < y) (t : ℝ) :
    KK α β (r * y) (r * t) = (r : ℂ) ^ (-(α + β)) * KK α β y t := by sorry
