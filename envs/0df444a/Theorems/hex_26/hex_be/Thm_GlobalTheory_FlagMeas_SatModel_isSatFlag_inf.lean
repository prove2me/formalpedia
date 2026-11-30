-- Prove2me | Theorems.hex_26.hex_be.Thm_GlobalTheory_FlagMeas_SatModel_isSatFlag_inf
-- name    : GlobalTheory.FlagMeas.SatModel.isSatFlag_inf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:19:19.772118+00:00
-- url     : https://prove2.me/theorems/26beec1e-64ac-5f2c-b009-0524bd2820a2
-- title:
--   Sat Model: is Sat Flag inf
-- statement:
--   The Sat Model construction uses the is Sat Flag inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsSatFlagOne.lean#L52-L62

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

theorem GlobalTheory.FlagMeas.SatModel.isSatFlag_inf (I : AutInst) (Λ : Submodule (𝓞 I.E) (Fin I.n → I.E))
    (hΛ : Submodule.span I.E (Λ : Set (Fin I.n → I.E)) = ⊤) {a : ℕ} (j : Fin a → ℕ)
    (W : Fin (a + 1) → Submodule I.E (Fin I.n → I.E)) (h0 : W 0 = ⊥) (hm : Monotone W)
    (hr : ∀ i : Fin a, Module.finrank I.E (W i.succ) = Module.finrank I.E (W i.castSucc) + j i)
    (hi : ∀ x ∈ W (Fin.last a), ∀ y ∈ W (Fin.last a), Formalism.UG.hform (starRingEnd I.E) I.J x y = 0) :
    IsSatFlag I Λ j fun i => Λ ⊓ (W i).restrictScalars (𝓞 I.E) := by sorry
