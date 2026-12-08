-- Prove2me | solution 3 for ReciprocityTheory.PGsh.funMat_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:11:58.47315+00:00
-- url     : https://prove2.me/submissions/d3e340b0-e0fb-4913-bbb7-e90fd2582572

import Definitions.hex_d6.hex_8f.Def_ReciprocityTheory_DualLattices_FischerAdjointStatement
import Definitions.hex_6c.hex_d5.Def_ReciprocityTheory_DualLattices_DetPolyMulCayleyOmegaPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix Finset
open ReciprocityTheory ReciprocityTheory.PGsh
variable {n : ℕ}
theorem solution : funMat (fun b : Fin n => b) = 1 := by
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
