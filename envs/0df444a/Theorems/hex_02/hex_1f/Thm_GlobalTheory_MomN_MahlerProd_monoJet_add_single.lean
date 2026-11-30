-- Prove2me | Theorems.hex_02.hex_1f.Thm_GlobalTheory_MomN_MahlerProd_monoJet_add_single
-- name    : GlobalTheory.MomN.MahlerProd.monoJet_add_single
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:12.716132+00:00
-- url     : https://prove2.me/theorems/021f4778-91e1-410c-8a2a-2e1e8b3ab5aa
-- title:
--   Mahler Prod: mono Jet add single
-- statement:
--   The Mahler Prod construction uses the mono Jet add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L65-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L65-L73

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

theorem GlobalTheory.MomN.MahlerProd.monoJet_add_single {κ : Type} [Fintype κ] (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f)
    (m : κ →₀ ℕ) (i : κ) : monoJet v f (m + Finsupp.single i 1) = monoJet v (dd (v i) f) m := by sorry
