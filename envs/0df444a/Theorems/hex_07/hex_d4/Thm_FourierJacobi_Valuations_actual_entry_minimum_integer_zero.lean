-- Prove2me | Theorems.hex_07.hex_d4.Thm_FourierJacobi_Valuations_actual_entry_minimum_integer_zero
-- name    : FourierJacobi.Valuations.actual_entry_minimum_integer_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:29:33.11586+00:00
-- url     : https://prove2.me/theorems/07d447fe-39a8-5397-943e-8a2555d08f3f
-- title:
--   Valuations: actual entry minimum integer zero
-- statement:
--   Specialization of the actual entry minimum to the existing integer table.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L123-L127
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Valuations/MatrixBridge.lean#L123-L127

import Definitions.hex_79.hex_49.Def_FourierJacobi_Algebra_Matrices
import Definitions.hex_02.hex_be.Def_FourierJacobi_Valuations_Cartan
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.AddGroupWithTop
import Mathlib.Tactic.LinearCombination
import Definitions.hex_db.hex_ff.Def_FourierJacobi_Valuations_MatrixBridge
set_option autoImplicit false
open FourierJacobi
open FourierJacobi.Valuations
open LocalMatrix
variable {K : Type*} [Field K]

theorem FourierJacobi.Valuations.actual_entry_minimum_integer_zero (v : AddValuation K (WithTop ℤ))
    (a x y : K) (k j h : ℤ) (hk : v a = k) (hj : v x = j) (hh : v y = h) :
    matrixMinimum v (g a x y 0) = (entryMinimum 0 k j h : WithTop ℤ) := by sorry
