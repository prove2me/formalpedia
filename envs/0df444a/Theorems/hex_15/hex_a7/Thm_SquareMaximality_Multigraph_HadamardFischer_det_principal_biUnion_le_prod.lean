-- Prove2me | Theorems.hex_15.hex_a7.Thm_SquareMaximality_Multigraph_HadamardFischer_det_principal_biUnion_le_prod
-- name    : SquareMaximality.Multigraph.HadamardFischer.det_principal_biUnion_le_prod
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:25:47.501211+00:00
-- url     : https://prove2.me/theorems/15a743e2-ec45-5dd8-bcc8-4ade7f133e73
-- title:
--   Hadamard Fischer: det principal bi Union le prod
-- statement:
--   Finite-family Hadamard--Fischer for pairwise disjoint principal blocks.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L219-L257
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/HadamardFischer.lean#L219-L257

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

theorem SquareMaximality.Multigraph.HadamardFischer.det_principal_biUnion_le_prod
    {E ι : Type*} [Fintype E] [DecidableEq E] [Fintype ι]
    {K : Matrix E E ℝ} (hK : K.PosSemidef)
    (F : ι → Finset E)
    (hdisj : Pairwise fun i j => Disjoint (F i) (F j)) :
    Matrix.det (principalSubmatrix K (Finset.univ.biUnion F)) ≤
      ∏ i, Matrix.det (principalSubmatrix K (F i)) := by sorry
