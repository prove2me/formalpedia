-- Prove2me | Theorems.hex_21.hex_95.Thm_GlobalTheory_FlagMeas_SatModel_finrank_span_image
-- name    : GlobalTheory.FlagMeas.SatModel.finrank_span_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:20.72848+00:00
-- url     : https://prove2.me/theorems/21953154-e460-5c23-85fd-20c44a33ca1a
-- title:
--   Sat Model: finrank span image
-- statement:
--   The Sat Model construction uses the finrank span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L132-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L132-L165

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SatModel
open Formalism.MainNotions.S GlobalTheory.Count

theorem GlobalTheory.FlagMeas.SatModel.finrank_span_image {E : Type} [Field E] {n : ℕ} (φ : E →+* ℂ) (s : Set (Fin n → E)) :
    Module.finrank ℂ (Submodule.span ℂ ((fun y : Fin n → E => fun l => φ (y l)) '' s)) =
      Module.finrank E (Submodule.span E s) := by sorry
