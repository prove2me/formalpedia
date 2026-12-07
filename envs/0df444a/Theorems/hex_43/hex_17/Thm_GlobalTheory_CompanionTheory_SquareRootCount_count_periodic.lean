-- Prove2me | Theorems.hex_43.hex_17.Thm_GlobalTheory_CompanionTheory_SquareRootCount_count_periodic
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.count_periodic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:05.981541+00:00
-- url     : https://prove2.me/theorems/431729dd-c6a9-532f-8d77-35bb8e79111a
-- title:
--   Square Root Count: count periodic
-- statement:
--   The Square Root Count construction uses the count periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L41-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L41-L65

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_7a.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootCountEqCardZmod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SquareRootCount

theorem GlobalTheory.CompanionTheory.SquareRootCount.count_periodic (n : ℤ) (e k : ℕ) :
    ((range (e * k)).filter fun x : ℕ => (e : ℤ) ∣ (x : ℤ) ^ 2 - n).card = k * rootCount n e := by sorry
