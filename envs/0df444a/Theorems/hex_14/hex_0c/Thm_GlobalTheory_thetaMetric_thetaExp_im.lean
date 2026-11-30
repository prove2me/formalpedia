-- Prove2me | Theorems.hex_14.hex_0c.Thm_GlobalTheory_thetaMetric_thetaExp_im
-- name    : GlobalTheory.thetaMetric_thetaExp_im
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:02.41647+00:00
-- url     : https://prove2.me/theorems/140c1df7-013c-471d-a589-ab6a4a6b3ad1
-- title:
--   Global Theory: theta Metric theta Exp im
-- statement:
--   The Global Theory construction uses the theta Metric theta Exp im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMetricTranslationInvariant.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMetricTranslationInvariant.lean#L13-L17

import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_db.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricTranslationInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory

theorem GlobalTheory.thetaMetric_thetaExp_im {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) (z : Fin g → ℂ) :
    (thetaExp τ x z).im =
      -(((fun i => x (Sum.inl i)) ᵥ* (τ.map Complex.im)) ⬝ᵥ fun i => x (Sum.inl i)) / 2 -
        (fun i => x (Sum.inl i)) ⬝ᵥ fun i => (z i).im := by sorry
