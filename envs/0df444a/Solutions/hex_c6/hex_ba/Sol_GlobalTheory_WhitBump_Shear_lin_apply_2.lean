-- Prove2me | solution 2 for GlobalTheory.WhitBump.Shear.lin_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:40:51.05784+00:00
-- url     : https://prove2.me/submissions/85557ccc-1ec2-451f-b797-b7d723e311b5

import Mathlib
import Definitions.hex_ee.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperDiagEqSdM
import Definitions.hex_79.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentTranslationMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix MeasureTheory GlobalTheory.WhitBump
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.WhitBump GlobalTheory.WhitBump.Shear
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem solution (u : Matrix (Fin n) (Fin n) (Cinf E)) (t : Vp E n) : lin u t = above (sU t * u) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
