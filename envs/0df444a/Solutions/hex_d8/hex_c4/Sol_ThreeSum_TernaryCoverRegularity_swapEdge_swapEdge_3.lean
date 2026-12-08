-- Prove2me | solution 3 for ThreeSum.TernaryCoverRegularity.swapEdge_swapEdge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:10.589582+00:00
-- url     : https://prove2.me/submissions/6272a35f-1468-4575-a46c-c594889318db

import Definitions.hex_83.hex_52.Def_Submission_ThreeSum_TernaryCoverLocal
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic
import Definitions.hex_8f.hex_c6.Def_Submission_ThreeSum_TernaryCoverRegularity
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.TernaryCoverRegularity
open Finset TernaryJointType TernaryCoverLocal
variable {L : ℕ}
theorem solution {α π : DigitType} (e : LocalEdge L α π) :
    swapEdge (swapEdge e) = e := by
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
  | (try unfold swapEdge; first | rfl | ring | abel | norm_num | simp_all | grind)
