-- Prove2me | solution 1 for GlobalTheory.KZ.SiegelModel.an_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:59:21.645321+00:00
-- url     : https://prove2.me/submissions/9b63e449-333c-495d-b8bb-4960d1ac6eff

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Definitions.hex_2d.hex_10.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SiegelNeZeroIff
import Theorems.hex_5a.hex_e4.Thm_GlobalTheory_KZ_SiegelModel_neBot_Hs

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
theorem _root_.solution : Function.Injective T.an := by
  have := neBot_Hs
  exact T.an.injective
end GlobalTheory.KZ.SiegelModel
