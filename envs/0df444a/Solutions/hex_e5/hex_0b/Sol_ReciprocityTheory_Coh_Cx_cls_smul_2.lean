-- Prove2me | solution 2 for ReciprocityTheory.Coh.Cx.cls_smul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:44:12.877512+00:00
-- url     : https://prove2.me/submissions/7f5ce370-f1b8-4e09-81a6-f3944c511dea

import Mathlib
import Definitions.hex_51.hex_c2.Def_ReciprocityTheory_GroupCohomology_CupConnRightStatement
import Definitions.hex_52.hex_e7.Def_ReciprocityTheory_GroupCohomology_DEqZeroOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.Coh
universe u
open ReciprocityTheory.Coh.Cx
variable {R : Type u} [CommRing R] {A B C : Cx R}
theorem solution {n : ℕ} (r : R) (x : A.X n) (hx : A.d n x = 0) :
    r • A.cls n x hx = A.cls n (r • x) (d_smul_eq_zero r hx) := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
