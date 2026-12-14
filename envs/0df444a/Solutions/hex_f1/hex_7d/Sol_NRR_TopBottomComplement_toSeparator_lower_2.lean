-- Prove2me | solution 2 for NRR.TopBottomComplement.toSeparator_lower
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:56.024797+00:00
-- url     : https://prove2.me/submissions/8f9f0de4-4690-4fa0-a170-229a9759547b

import Mathlib
import Definitions.hex_2a.hex_37.Def_NRR_Multivalued_Separator_Basic
import Definitions.hex_c5.hex_8b.Def_NRR_Multivalued_Separator_Complement
set_option autoImplicit true
open NRR
open NRR.TopBottomComplement
variable {X : Type*} [TopologicalSpace X]
variable {carrier : Set (X × SignedInterval)}
theorem solution
    (D : TopBottomComplement X carrier)
    (hcarrier : IsClosed carrier) :
    (D.toSeparator hcarrier).lower = D.lower := by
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
  | (try unfold D.toSeparator; try unfold lower; try unfold D.lower; first | rfl | ring | abel | norm_num | simp_all | grind)
