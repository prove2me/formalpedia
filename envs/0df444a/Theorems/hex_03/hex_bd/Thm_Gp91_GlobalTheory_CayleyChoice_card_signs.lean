-- Prove2me | Theorems.hex_03.hex_bd.Thm_Gp91_GlobalTheory_CayleyChoice_card_signs
-- name    : Gp91.GlobalTheory.CayleyChoice.card_signs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:43:10.339331+00:00
-- url     : https://prove2.me/theorems/03bd6064-1057-56e3-908f-95c312ac5f56
-- title:
--   Cayley Choice: card signs
-- statement:
--   The Cayley Choice construction uses the card signs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/CayleyExistsAndAny.lean#L155-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PieriRules/ThetaBesselIsometries/CayleyExistsAndAny.lean#L155-L172

import Mathlib
import Definitions.hex_d0.hex_c0.Def_CompanionTheory_AutomorphicTheory_PieriRules_PieriDegreeBounds_Imports
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_9a.hex_7a.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_CayleyExistsAndAny
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Gp91
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open Gp91.GlobalTheory Gp91.GlobalTheory.CayleyChoice
open PI.UpqRep
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ε : Fin n → Bool}
  {σ σ' : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem Gp91.GlobalTheory.CayleyChoice.card_signs (k r : ℕ) (hk : 1 ≤ k) :
    (univ.filter fun i => PI.BesselPeriodGGP.eps48 k r i = true).card = k + r := by sorry
