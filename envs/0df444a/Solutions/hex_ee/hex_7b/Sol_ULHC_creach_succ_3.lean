-- Prove2me | solution 3 for ULHC.creach_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:02:43.194492+00:00
-- url     : https://prove2.me/submissions/1522f3c1-b5bd-4b5f-9022-c90c6e820227

import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
import Definitions.hex_96.hex_fd.Def_ULHC_Comp
set_option autoImplicit true
open ULHC
open Finset
variable {V : Finset Pt} {F : Finset Edge}
theorem solution (x : Pt) (k : ℕ) :
    creach F x (k + 1) = creach F x k ∪ (creach F x k).biUnion (fnbr F) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold creach; try unfold biUnion; try unfold fnbr; first | rfl | omega | ring | norm_num | simp_all | grind)
