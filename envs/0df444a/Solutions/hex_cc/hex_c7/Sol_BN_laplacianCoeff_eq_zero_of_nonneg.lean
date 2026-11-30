-- Prove2me | solution 1 for BN.laplacianCoeff_eq_zero_of_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:04:40.687473+00:00
-- url     : https://prove2.me/submissions/d2dbfad7-aa06-432f-a682-973917acc92f

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution {X : Matrix n n ℝ}
    (h : ∀ i j, 0 ≤ X i j) (i j : n) : laplacianCoeff X i j = 0 := by
  unfold laplacianCoeff
  split_ifs with hcond
  · exact (not_lt.mpr (h i j) hcond.2).elim
  · rfl
end BN
