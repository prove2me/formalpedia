-- Prove2me | Theorems.hex_42.hex_7e.Thm_GlobalTheory_CompanionTheory_HalfWeight_sum_range_zmod
-- name    : GlobalTheory.CompanionTheory.HalfWeight.sum_range_zmod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:00:04.712415+00:00
-- url     : https://prove2.me/theorems/427ea05d-af83-52b0-97d4-8e6621a576cc
-- title:
--   Half Weight: sum range zmod
-- statement:
--   The Half Weight construction uses the sum range zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootOfUnityCharacterPeriodic.lean#L53-L66

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset

theorem GlobalTheory.CompanionTheory.HalfWeight.sum_range_zmod (d : ℕ) [NeZero d] (f : ℤ → ℂ) :
    ∑ x ∈ range d, f (x : ℤ) = ∑ y : ZMod d, f ((y.val : ℕ) : ℤ) := by sorry
