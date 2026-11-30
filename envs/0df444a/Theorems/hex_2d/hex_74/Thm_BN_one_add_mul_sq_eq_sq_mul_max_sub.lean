-- Prove2me | Theorems.hex_2d.hex_74.Thm_BN_one_add_mul_sq_eq_sq_mul_max_sub
-- name    : BN.one_add_mul_sq_eq_sq_mul_max_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:49:44.244974+00:00
-- url     : https://prove2.me/theorems/2d749da8-a4f5-5b43-9ff7-3632b19565fe
-- title:
--   BN: one add mul sq eq sq mul max sub
-- statement:
--   EL07: `(1 + s t)² = s² (t - (-1/s))₊²` for `s, t > 0`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L758-L768
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Elim.lean#L758-L768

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

theorem BN.one_add_mul_sq_eq_sq_mul_max_sub {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (1 + s * t) ^ 2 = s ^ 2 * (max (t - (-1 / s)) 0) ^ 2 := by sorry
