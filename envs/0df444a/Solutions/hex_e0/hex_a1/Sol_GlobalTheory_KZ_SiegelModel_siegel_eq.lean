-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.siegel_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:07:35.482293+00:00
-- url     : https://prove2.me/submissions/91cc2a95-d1fb-4eb6-b362-924de1d8706a

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_f6.hex_41.Thm_GlobalTheory_KZ_SiegelModel_an_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SiegelModel
open GlobalTheory.Sieg GlobalTheory.Sieg.Model
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {ε : Ω →+* ℂ} (T : Tower Ω ε)
namespace GlobalTheory.KZ.SiegelModel
theorem _root_.solution {c : ℕ} {x : Fin 2 → ℚ} {f : T.K} (hf : T.an f = ((sgC c x : ℂ → ℂ) : Mero)) :
    siegel T c x = f := by
  have hex : ∃ f : T.K, T.an f = ((sgC c x : ℂ → ℂ) : Mero) := ⟨f, hf⟩
  unfold siegel
  rw [dif_pos hex]
  exact an_injective T (hex.choose_spec.trans hf.symm)
end GlobalTheory.KZ.SiegelModel
