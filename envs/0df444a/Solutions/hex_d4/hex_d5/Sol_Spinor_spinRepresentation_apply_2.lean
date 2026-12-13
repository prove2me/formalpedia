-- Prove2me | solution 2 for Spinor.spinRepresentation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:08.240811+00:00
-- url     : https://prove2.me/submissions/3481036b-d83d-4507-a165-6658df14b2f5

import Mathlib
import Definitions.hex_6b.hex_50.Def_Spinor_CliffordAction
import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
theorem solution (x : spinGroup Q) :
    spinRepresentation Q x = cliffordAction Q x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold spinRepresentation; try unfold cliffordAction; first | rfl | simp_all | ring | omega | grind | aesop)
