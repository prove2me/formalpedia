-- Prove2me | solution 2 for ReciprocityTheory.MultiplicativeHeights.waExt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:51:56.840496+00:00
-- url     : https://prove2.me/submissions/20f95295-b84d-48d8-9084-da764176f120

import Definitions.hex_53.hex_ed.Def_ReciprocityTheory_SemistableReduction_SemiDegAA
import Definitions.hex_d1.hex_13.Def_ReciprocityTheory_SemistableReduction_SemiDegAB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Module
theorem solution {α : Type} {n : ℕ} (x y : α) (f : Fin n → α) :
    waExt x y f 0 = x := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
