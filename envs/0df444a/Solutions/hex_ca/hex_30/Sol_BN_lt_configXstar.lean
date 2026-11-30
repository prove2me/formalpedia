-- Prove2me | solution 1 for BN.lt_configXstar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:41:58.85423+00:00
-- url     : https://prove2.me/submissions/75bd7f0c-4ced-4498-ada1-5592c129e0f6

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Theorems.hex_89.hex_57.Thm_BN_configXstar_succ

set_option autoImplicit true
open BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (t : Fin k → ℝ) (i : Fin k) : t i < configXstar t := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    rw [configXstar_succ]
    have hle : t i ≤ univ.sup' univ_nonempty t := by
      rw [le_sup'_iff]
      exact ⟨i, mem_univ i, le_rfl⟩
    exact lt_add_of_le_of_pos hle zero_lt_one
end BN
