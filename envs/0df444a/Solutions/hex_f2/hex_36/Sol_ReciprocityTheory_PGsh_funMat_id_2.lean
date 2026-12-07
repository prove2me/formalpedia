-- Prove2me | solution 2 for ReciprocityTheory.PGsh.funMat_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:26:14.430276+00:00
-- url     : https://prove2.me/submissions/e4e0b6c2-bba9-43aa-a075-bad740a8d0e9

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
