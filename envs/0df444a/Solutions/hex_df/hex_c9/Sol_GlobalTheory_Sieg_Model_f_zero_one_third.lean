-- Prove2me | solution 1 for GlobalTheory.Sieg.Model.f_zero_one_third
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:19:58.65626+00:00
-- url     : https://prove2.me/submissions/769586cd-44c5-4bef-a1b9-7fadf8061955

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped UpperHalfPlane
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Model
namespace GlobalTheory.Sieg.Model
theorem _root_.solution (b : ℚ) : f0 1 ![4 / 3, b] = 1 / 6 := by
  have : Int.fract (4 / 3 : ℚ) = 1 / 3 := by
    rw [Int.fract_eq_iff]; exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
  simp [f0, this]
  norm_num
end GlobalTheory.Sieg.Model
