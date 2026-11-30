-- Prove2me | Theorems.hex_40.hex_53.Thm_BN_MX_zBlock_leading_det_pos
-- name    : BN.MX_zBlock_leading_det_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:46:10.867783+00:00
-- url     : https://prove2.me/theorems/40538ce2-2e33-5aab-a42c-175b9856d860
-- title:
--   BN: MX z Block leading det pos
-- statement:
--   EL03: leading principal minors of the `z`-block are positive.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L302-L307
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L302-L307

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
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}

theorem BN.MX_zBlock_leading_det_pos (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    {m : ℕ} (hm : m ≤ k) :
    0 < (((M (Xconfig s t ρ x)).submatrix (idxZ (p := p)) (idxZ (p := p))).submatrix
      (Fin.castLE hm) (Fin.castLE hm)).det := by sorry
