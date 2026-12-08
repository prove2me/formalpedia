-- Prove2me | solution 3 for Formalism.HC.ModData.frame_e
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:34.151638+00:00
-- url     : https://prove2.me/submissions/01bf3669-e1aa-45f0-8e71-ffab43b2c9dd

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_b6.hex_43.Thm_Formalism_HC_EvenData_frame_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
theorem solution : D.frame.e = D.e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold D.frame.e; try unfold D.e; first | rfl | ring | abel | norm_num | simp_all | grind)
