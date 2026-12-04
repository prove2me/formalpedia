-- Prove2me | Theorems.hex_45.hex_97.Thm_GlobalTheory_SmallPrimeIdeal_le_one_of_le_one
-- name    : GlobalTheory.SmallPrimeIdeal.le_one_of_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:38:55.175478+00:00
-- url     : https://prove2.me/theorems/45979d1d-b070-58da-82c9-e5bebe6cc5c7
-- title:
--   Small Prime Ideal: le one of le one
-- statement:
--   The Small Prime Ideal construction uses the le one of le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallIdealNeBot.lean#L117-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallIdealNeBot.lean#L117-L166

import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WdOfMono0L
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallIdealNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SmallPrimeIdeal
open NumberField

theorem GlobalTheory.SmallPrimeIdeal.le_one_of_le_one {L : Type} [Field L] [NumberField L] {l : ℕ} [Fact l.Prime]
    (a b : L →+* PadicAlgCl l)
    (h : ∀ x : 𝓞 L, ‖a (x : L)‖ < 1 ↔ ‖b (x : L)‖ < 1) (x : L) (hx : ‖a x‖ ≤ 1) :
    ‖b x‖ ≤ 1 := by sorry
