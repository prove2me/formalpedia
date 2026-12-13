-- Prove2me | solution 2 for NRR.TopBottomSeparator.toNiceMV_eval
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:52:46.649486+00:00
-- url     : https://prove2.me/submissions/808ffb45-0dae-48eb-878b-fd80496d3be5

import Mathlib
import Definitions.hex_3d.hex_e6.Def_NRR_Multivalued_Separator_SignedDistance
import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_6e.hex_08.Def_NRR_Multivalued_Separator_ToNiceMV
set_option autoImplicit true
open NRR
open NRR.TopBottomSeparator
variable {X : Type*} [MetricSpace X] [Nonempty X]
theorem solution
    (S : TopBottomSeparator X)
    (x : X) (t : SignedInterval) :
    S.toNiceMV.eval x t = S.signedDistance (x, t) := by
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
  | (try unfold S.toNiceMV.eval; try unfold S.signedDistance; first | rfl | ring | abel | norm_num | simp_all | grind)
