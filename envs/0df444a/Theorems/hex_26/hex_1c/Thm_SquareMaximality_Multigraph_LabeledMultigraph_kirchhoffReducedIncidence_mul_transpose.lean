-- Prove2me | Theorems.hex_26.hex_1c.Thm_SquareMaximality_Multigraph_LabeledMultigraph_kirchhoffReducedIncidence_mul_transpose
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffReducedIncidence_mul_transpose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:27.077892+00:00
-- url     : https://prove2.me/theorems/261c677e-1f09-5634-9be5-78362083de16
-- title:
--   Labeled Multigraph: kirchhoff Reduced Incidence mul transpose
-- statement:
--   Root-row deletion commutes with the integral incidence Gram
--   factorization.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L301-L312
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L301-L312

import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Definitions.hex_7f.hex_6c.Def_SquareMaximality_Inputs_MatrixTreeProof
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped BigOperators Matrix Polynomial
noncomputable section
universe uV uE
variable {V : Type uV} {E : Type uE} [DecidableEq V]
    (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidableEqE
attribute [local instance 100] SquareMaximality.Multigraph.LabeledMultigraph.matrixTreeProofDecidable

theorem SquareMaximality.Multigraph.LabeledMultigraph.kirchhoffReducedIncidence_mul_transpose
    [Fintype V] [Fintype E] (root : V) :
    G.kirchhoffReducedIncidence root *
        (G.kirchhoffReducedIncidence root)ᵀ =
      G.reducedLaplacian ℤ root := by sorry
