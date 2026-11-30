-- Prove2me | Theorems.hex_00.hex_93.Thm_BN_det_block_triangular_add
-- name    : BN.det_block_triangular_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:37:28.35378+00:00
-- url     : https://prove2.me/theorems/00939949-cc9e-40ff-83ba-b1c9a064b21b
-- title:
--   BN: det block triangular add
-- statement:
--   Block-triangular determinant after splitting `Fin (m + n)` as `Fin m ⊕ Fin n`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L324-L346
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L324-L346

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Basic
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
set_option autoImplicit true
open BN
open Matrix
variable {ι κ : Type*}

theorem BN.det_block_triangular_add {m n : ℕ}
    (M : Matrix (Fin (m + n)) (Fin (m + n)) ℝ)
    (hz : ∀ (i : Fin n) (j : Fin m), M (Fin.natAdd m i) (Fin.castAdd n j) = 0) :
    M.det =
      (M.submatrix (Fin.castAdd n) (Fin.castAdd n)).det *
        (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det := by sorry
