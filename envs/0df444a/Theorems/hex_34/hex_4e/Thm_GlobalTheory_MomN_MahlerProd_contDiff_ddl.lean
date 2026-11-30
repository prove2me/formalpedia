-- Prove2me | Theorems.hex_34.hex_4e.Thm_GlobalTheory_MomN_MahlerProd_contDiff_ddl
-- name    : GlobalTheory.MomN.MahlerProd.contDiff_ddl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:48:04.300921+00:00
-- url     : https://prove2.me/theorems/344ef5f8-2023-4fb2-a08b-edf6220d7e0d
-- title:
--   Mahler Prod: cont Diff ddl
-- statement:
--   The Mahler Prod construction uses the cont Diff ddl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L20-L23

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
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomN.MahlerProd.contDiff_ddl {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) :
    ∀ L : List κ, ContDiff ℂ ∞ (ddl v L f)
  := by sorry
