-- Prove2me | Theorems.hex_3d.hex_51.Thm_GlobalTheory_IwConst_finrank_le_card_of_isotropic
-- name    : GlobalTheory.IwConst.finrank_le_card_of_isotropic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:04:07.419138+00:00
-- url     : https://prove2.me/theorems/3d51019b-2a76-551a-9c35-263b2f5a6598
-- title:
--   Iw Const: finrank le card of isotropic
-- statement:
--   The Iw Const construction uses the finrank le card of isotropic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagDimensionCount.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsotropicFlagDimensionCount.lean#L9-L41

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_88.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagDimensionCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwConst

theorem GlobalTheory.IwConst.finrank_le_card_of_isotropic {n : ℕ} (ε : Fin n → Bool) (V : Submodule ℂ (Fin n → ℂ))
    (hV : ∀ x ∈ V, star x ⬝ᵥ (Formalism.REAL.Jm ε *ᵥ x) = 0) (b : Bool) :
    Module.finrank ℂ V ≤ (univ.filter fun a => ε a = b).card := by sorry
