-- Prove2me | solution 1 for GlobalTheory.Sieg.sg_T_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:09:53.202483+00:00
-- url     : https://prove2.me/submissions/e11b9c7d-0057-4c46-8b53-48a8999262ff

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedSiegelUnitModularGroupTSmul
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_Sieg_coe_T_smul
import Theorems.hex_8f.hex_c6.Thm_GlobalTheory_Sieg_ee_add_one
import Theorems.hex_4f.hex_92.Thm_GlobalTheory_Sieg_pt_T_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg
namespace GlobalTheory.Sieg
theorem _root_.solution : ∀ (c : ℕ) (x : Fin 2 → ℚ) (τ : ℍ), sg c x (ModularGroup.T • τ) = sg c (act x ModularGroup.T) τ := by
  intro c x τ
  simp only [sg]
  rw [pt_T_smul, coe_T_smul, ee_add_one]
end GlobalTheory.Sieg
