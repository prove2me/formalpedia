-- Prove2me | Theorems.hex_08.hex_d0.Thm_GlobalTheory_CompanionTheory_SquareRootCount_rootSum_eq
-- name    : GlobalTheory.CompanionTheory.SquareRootCount.rootSum_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:07.72279+00:00
-- url     : https://prove2.me/theorems/08d0641a-7d60-5b7d-a307-8833da8c45c7
-- title:
--   Square Root Count: root Sum eq
-- statement:
--   The Square Root Count construction uses the root Sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L135-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RootCountEqCardZmod.lean#L135-L176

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

theorem GlobalTheory.CompanionTheory.SquareRootCount.rootSum_eq (n : ℤ) {d : ℕ} (hd : 0 < d) :
    rootSum n d
      = (d : ℂ) * ∑ e ∈ d.divisors, (ArithmeticFunction.moebius (d / e) : ℂ) * (rootCount n e : ℂ) := by sorry
