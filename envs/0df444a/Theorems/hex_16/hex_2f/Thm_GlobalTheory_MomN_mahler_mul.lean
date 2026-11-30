-- Prove2me | Theorems.hex_16.hex_2f.Thm_GlobalTheory_MomN_mahler_mul
-- name    : GlobalTheory.MomN.mahler_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:59:58.220283+00:00
-- url     : https://prove2.me/theorems/162f0e0a-6d98-5c6d-a65a-3abce9e78009
-- title:
--   Mom N: mahler mul
-- statement:
--   The Mom N construction uses the mahler mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L287-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L287-L295

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN
open GlobalTheory.MomN.MahlerProd
open scoped ContDiff

theorem GlobalTheory.MomN.mahler_mul (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (κ : Type) [Fintype κ] [DecidableEq κ]
    (v : κ → V) (F G : V → ℂ) (hF : ContDiff ℂ ⊤ F) (hG : ContDiff ℂ ⊤ G) (n : κ → ℕ) :
    mahler v (fun z => F z * G z) n = ∑ k ∈ Fintype.piFinset (fun i => Finset.range (n i + 1)),
      mahler v F k * mahler v G (fun i => n i - k i) := by sorry
