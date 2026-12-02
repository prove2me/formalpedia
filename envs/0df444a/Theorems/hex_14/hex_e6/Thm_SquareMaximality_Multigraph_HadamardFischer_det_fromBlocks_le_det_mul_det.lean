-- Prove2me | Theorems.hex_14.hex_e6.Thm_SquareMaximality_Multigraph_HadamardFischer_det_fromBlocks_le_det_mul_det
-- name    : SquareMaximality.Multigraph.HadamardFischer.det_fromBlocks_le_det_mul_det
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:48.810321+00:00
-- url     : https://prove2.me/theorems/14e6f806-6d7f-5282-b4a7-4ad478d2df18
-- title:
--   Hadamard Fischer: det from Blocks le det mul det
-- statement:
--   Two-block Hadamard--Fischer: a positive-semidefinite block matrix has
--   determinant at most the product of the two diagonal-block determinants.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L110-L160
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L110-L160

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.HadamardFischer
open scoped BigOperators Matrix MatrixOrder

theorem SquareMaximality.Multigraph.HadamardFischer.det_fromBlocks_le_det_mul_det
    {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix m n ℝ} {D : Matrix n n ℝ}
    (hM : (Matrix.fromBlocks A B Bᴴ D).PosSemidef) :
    Matrix.det (Matrix.fromBlocks A B Bᴴ D) ≤
      Matrix.det A * Matrix.det D := by sorry
