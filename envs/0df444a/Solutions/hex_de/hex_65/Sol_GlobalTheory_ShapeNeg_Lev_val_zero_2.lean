-- Prove2me | solution 2 for GlobalTheory.ShapeNeg.Lev.val_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:29:13.369483+00:00
-- url     : https://prove2.me/submissions/8bee98c8-63e8-4515-ab55-2106823cdb65

import Mathlib
import Definitions.hex_b0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevRepZApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShapeNeg
variable {O : Type} [CommRing O] (M : Type) [AddCommGroup M] [Module O M]
variable {M}
theorem solution {c : O} : (0 : Lev M c).val = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
