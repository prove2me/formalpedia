-- Prove2me | solution 3 for BN.elimEE_none_none
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:40:33.448629+00:00
-- url     : https://prove2.me/submissions/f93fde90-745d-4dab-bf21-a81598f46300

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
  | (try unfold elimEE; try unfold none; try unfold Xconfig; first | rfl | omega | ring | norm_num | simp_all | grind)
