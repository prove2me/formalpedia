-- Prove2me | Theorems.hex_40.hex_22.Thm_GlobalTheory_OrbitTerm_haarGL_singular
-- name    : GlobalTheory.OrbitTerm.haarGL_singular
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T10:45:58.12492+00:00
-- url     : https://prove2.me/theorems/402244d4-3f82-4041-b17d-83c1d812a255
-- title:
--   Orbit Term: haar GL singular
-- statement:
--   The Orbit Term construction uses the haar GL singular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CovolEqOfAedisjoint.lean#L78-L84

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.OrbitTerm.haarGL_singular (hj : 1 ≤ j) : haarGL E j {g | 0 < detNorm E j g}ᶜ = 0 := by sorry
