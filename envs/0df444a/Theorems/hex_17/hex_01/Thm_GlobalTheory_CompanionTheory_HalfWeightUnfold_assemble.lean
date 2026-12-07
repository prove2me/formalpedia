-- Prove2me | Theorems.hex_17.hex_01.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_assemble
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.assemble
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:46.889619+00:00
-- url     : https://prove2.me/theorems/1701ddca-8c40-5422-8f69-25a1f2b75a31
-- title:
--   Half Weight Unfold: assemble
-- statement:
--   The Half Weight Unfold construction uses the assemble property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L122-L128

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.assemble (Xd Pd Cd A T Y g Dh Rc Q n KU Kwi Lm Lp dm dp Kv : ℂ) (h1 : Xd * Pd = Cd)
    (h2 : Q * Rc * n = KU * Kwi) (h3 : Lm * Lp = 1) (h4 : dm * dp = Dh) (h5 : Kv = Lp * dp * KU) :
    (Xd * Q * A) * (Pd * g * Dh * Rc * T) * (Y * n) =
      A * T * (Y * Lm * Kwi) * (Cd * dm * g * Kv) := by sorry
