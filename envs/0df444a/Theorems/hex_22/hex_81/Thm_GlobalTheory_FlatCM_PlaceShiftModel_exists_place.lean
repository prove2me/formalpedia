-- Prove2me | Theorems.hex_22.hex_81.Thm_GlobalTheory_FlatCM_PlaceShiftModel_exists_place
-- name    : GlobalTheory.FlatCM.PlaceShiftModel.exists_place
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:34:15.225728+00:00
-- url     : https://prove2.me/theorems/2281df59-05bb-5c34-b3a0-ce29c05c70da
-- title:
--   Place Shift Model: exists place
-- statement:
--   The Place Shift Model construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/PointShiftStOfPlaceShiftSt.lean#L29-L59

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.PlaceShiftModel
open NumberField IsDedekindDomain GlobalTheory.CompHt GlobalTheory.HTLat
variable {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]

theorem GlobalTheory.FlatCM.PlaceShiftModel.exists_place (τ : E →+* ℂ_[ℓ]) :
    ∃ w : HeightOneSpectrum (𝓞 E), ∀ a : 𝓞 E, a ∈ w.asIdeal ↔ ‖τ (a : E)‖ < 1 := by sorry
