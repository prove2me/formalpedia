-- Prove2me | solution 2 for BN.elimEE_none_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:23:59.808999+00:00
-- url     : https://prove2.me/submissions/26e85e77-9f4f-424b-a2f5-b04e8dd21e49

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
theorem solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) :
    elimEE s t ρ x none none = M (Xconfig s t ρ x) idxZ0 idxZ0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
