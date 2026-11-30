-- Prove2me | Theorems.hex_32.hex_ac.Thm_GlobalTheory_MomN_MahlerProd_jet_eq
-- name    : GlobalTheory.MomN.MahlerProd.jet_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:45.02903+00:00
-- url     : https://prove2.me/theorems/32ac7021-f272-4cd5-8be4-f336bd8f9d9a
-- title:
--   Mahler Prod: jet eq
-- statement:
--   The Mahler Prod construction uses the jet eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L25-L38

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

theorem GlobalTheory.MomN.MahlerProd.jet_eq {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) :
    ∀ (L : List κ) (x : V), iteratedFDeriv ℂ L.length f x (fun i => v (L.get i)) = ddl v L f x
  := by sorry
