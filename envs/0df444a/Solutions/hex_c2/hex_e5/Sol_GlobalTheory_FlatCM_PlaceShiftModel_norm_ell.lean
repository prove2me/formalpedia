-- Prove2me | solution 1 for GlobalTheory.FlatCM.PlaceShiftModel.norm_ell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:35:06.732088+00:00
-- url     : https://prove2.me/submissions/3d97e7a0-8531-4ff5-ab56-74b77c59a6e9

import Mathlib
import Definitions.hex_82.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PlaceShiftSt
import Definitions.hex_39.hex_08.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_PointShiftStOfPlaceShiftSt
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatCM GlobalTheory.FlatCM.PlaceShiftModel
open NumberField IsDedekindDomain GlobalTheory.CompHt GlobalTheory.HTLat
variable {E : Type} [Field E] [NumberField E] {ℓ : ℕ} [Fact ℓ.Prime]
namespace GlobalTheory.FlatCM.PlaceShiftModel
theorem _root_.solution : ‖(ℓ : ℂ_[ℓ])‖ < 1 := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] ℂ_[ℓ]), norm_algebraMap']
  exact Padic.norm_p_lt_one
end GlobalTheory.FlatCM.PlaceShiftModel
