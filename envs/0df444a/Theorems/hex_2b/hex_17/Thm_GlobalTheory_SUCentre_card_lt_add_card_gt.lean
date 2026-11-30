-- Prove2me | Theorems.hex_2b.hex_17.Thm_GlobalTheory_SUCentre_card_lt_add_card_gt
-- name    : GlobalTheory.SUCentre.card_lt_add_card_gt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:41:58.80314+00:00
-- url     : https://prove2.me/theorems/2b17c6da-2407-55f7-9320-48e08217aa87
-- title:
--   SUCentre: card lt add card gt
-- statement:
--   The SUCentre construction uses the card lt add card gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L9-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HarishChandraCentralAction.lean#L9-L26

import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
import Definitions.hex_d7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HarishChandraCentralAction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.DSSU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.SUCentre

theorem GlobalTheory.SUCentre.card_lt_add_card_gt {n : ℕ} (lam : Fin n → ℝ) (hinj : Function.Injective lam) (a : Fin n) :
    ((univ.filter fun b => lam b < lam a).card : ℝ) + ((univ.filter fun b => lam a < lam b).card : ℝ) + 1 = n := by sorry
