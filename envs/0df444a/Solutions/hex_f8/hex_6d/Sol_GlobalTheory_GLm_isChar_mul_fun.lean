-- Prove2me | solution 1 for GlobalTheory.GLm.isChar_mul_fun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:45:46.701719+00:00
-- url     : https://prove2.me/submissions/d9eea7e8-99e4-4114-b2da-ef707e85e813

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
namespace GlobalTheory.GLm
theorem _root_.solution {G : Type} [Group G] (α β : G → ℂ) (hα : IsChar α) (hβ : IsChar β) :
    IsChar (fun x => α x * β x) := by
  obtain ⟨V, hV⟩ := hα
  obtain ⟨W, hW⟩ := hβ
  refine ⟨CategoryTheory.MonoidalCategoryStruct.tensorObj V W, fun x => ?_⟩
  rw [FDRep.char_tensor, Pi.mul_apply, hV, hW]
end GlobalTheory.GLm
