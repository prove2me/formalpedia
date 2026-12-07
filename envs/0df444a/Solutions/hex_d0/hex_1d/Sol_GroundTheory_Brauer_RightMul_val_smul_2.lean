-- Prove2me | solution 2 for GroundTheory.Brauer.RightMul.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:20:49.409413+00:00
-- url     : https://prove2.me/submissions/8e3ef320-46fa-41cd-8107-70bfbfada060

import Mathlib
import Definitions.hex_be.hex_52.Def_GroundTheory_Brauer_BaseChange
import Definitions.hex_b7.hex_97.Def_GroundTheory_Brauer_DoubleCentralizer
import Definitions.hex_6a.hex_57.Def_GroundTheory_Brauer_Degree
import Definitions.hex_8d.hex_1a.Def_GroundTheory_Brauer_Splitting
import Theorems.hex_bb.hex_93.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Brauer
open TensorProduct Module
universe u v w
variable {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {L : Type*} [Field L]
  [Algebra K L]
open GroundTheory.Brauer.RightMul
variable (ι : L →ₐ[K] A)
theorem solution (l : L) (x : RightMul ι) : (l • x).val = x.val * ι l := by 
  rfl
