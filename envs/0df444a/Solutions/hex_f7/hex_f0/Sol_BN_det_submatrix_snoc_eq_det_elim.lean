-- Prove2me | solution 1 for BN.det_submatrix_snoc_eq_det_elim
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:09:03.966897+00:00
-- url     : https://prove2.me/submissions/d0a2cdda-74e6-4dd4-971c-00b69ecf3bd1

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
import Theorems.hex_47.hex_18.Thm_BN_snoc_eq_elim_comp_finSumFinEquiv_symm
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix


set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (A : Matrix ι ι ℝ) (e : Fin r → ι) (α j : ι) :
    (A.submatrix (Fin.snoc e α) (Fin.snoc e j)).det =
      (A.submatrix (Sum.elim e fun _ : Fin 1 ↦ α)
        (Sum.elim e fun _ : Fin 1 ↦ j)).det := by
  have hα := snoc_eq_elim_comp_finSumFinEquiv_symm e α
  have hj := snoc_eq_elim_comp_finSumFinEquiv_symm e j
  rw [hα, hj, ← submatrix_submatrix, det_submatrix_equiv_self]
end BN
