-- Prove2me | Theorems.hex_3e.hex_de.Thm_GlobalTheory_CompanionTheory_HalfWeightUnfold_kap_eq
-- name    : GlobalTheory.CompanionTheory.HalfWeightUnfold.kap_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:02:05.239753+00:00
-- url     : https://prove2.me/theorems/3ede7f0a-46d3-5786-a152-d0e3b79da8aa
-- title:
--   Half Weight Unfold: kap eq
-- statement:
--   The Half Weight Unfold construction uses the kap eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L58-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NeZeroOfRePos.lean#L58-L80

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

theorem GlobalTheory.CompanionTheory.HalfWeightUnfold.kap_eq (k ν : ℕ) (s u : ℂ) (hu : 0 < u.im) :
    kap k ν (om k ν s) u = I ^ k * (-I) ^ ν * KK (al k ν s) (be k ν s) u.im u.re := by sorry
