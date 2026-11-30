-- Prove2me | Theorems.hex_21.hex_dd.Thm_BN_truncatedSquare_unrestricted_chamber_minor_nonneg
-- name    : BN.truncatedSquare_unrestricted_chamber_minor_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:05:36.655165+00:00
-- url     : https://prove2.me/theorems/21ddd213-3b58-5893-8462-3ac24fbfad50
-- title:
--   BN: truncated Square unrestricted chamber minor nonneg
-- statement:
--   TN11. Increasing minors of a truncated matrix in the unrestricted chamber.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L293-L305
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Truncated.lean#L293-L305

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

theorem BN.truncatedSquare_unrestricted_chamber_minor_nonneg {k n : ℕ} [NeZero k]
    {a t : Fin k → ℝ} (ha : Monotone a) (ht : Monotone t)
    (h : a (finLast k) ≤ t 0) (I J : Fin n → Fin k)
    (hI : Monotone I) (hJ : Monotone J) :
    0 ≤ ((truncatedSquare a t).submatrix I J).det := by sorry
