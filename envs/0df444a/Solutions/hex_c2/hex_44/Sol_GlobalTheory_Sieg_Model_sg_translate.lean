-- Prove2me | solution 1 for GlobalTheory.Sieg.Model.sg_translate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:20:28.225884+00:00
-- url     : https://prove2.me/submissions/cabc6651-8b46-4281-8bd5-4a43a6e1a59f

import Mathlib
import Definitions.hex_70.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CthFac
import Definitions.hex_39.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MultipliableAndSgNeZero
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_Sieg_Model_ee_add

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
theorem _root_.solution (c : ℕ) (x : Fin 2 → ℚ) (τ τ' : ℍ) (h : (τ' : ℂ) = τ + 1) :
    sg c x τ' = sg c ![x 0, x 0 + x 1] τ := by
  have e1 : ee 1 = 1 := by simp [ee]
  unfold sg
  congr 1
  · rw [h, ee_add, e1, mul_one]
  · congr 1; simp [pt, h]; ring
end GlobalTheory.Sieg.Model
