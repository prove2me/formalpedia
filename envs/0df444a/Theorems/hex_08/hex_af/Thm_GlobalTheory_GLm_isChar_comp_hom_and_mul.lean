-- Prove2me | Theorems.hex_08.hex_af.Thm_GlobalTheory_GLm_isChar_comp_hom_and_mul
-- name    : GlobalTheory.GLm.isChar_comp_hom_and_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T18:50:23.793345+00:00
-- url     : https://prove2.me/theorems/08afaf28-4248-5b42-94ad-0e0e58eebde9
-- title:
--   GLm: is Char comp hom and mul
-- statement:
--   The GLm construction uses the is Char comp hom and mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepCompHomAndMul.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharacterOfFDRepCompHomAndMul.lean#L20-L24

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharacterOfFDRepCompHomAndMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm

theorem GlobalTheory.GLm.isChar_comp_hom_and_mul :
    (∀ (G M : Type) [Group G] [Group M] (π : G →* M) (χ : M → ℂ),
      IsChar χ → IsChar (fun x => χ (π x))) ∧
    ∀ (G : Type) [Group G] (α β : G → ℂ), IsChar α → IsChar β → IsChar (fun x => α x * β x) := by sorry
