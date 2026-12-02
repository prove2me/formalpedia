-- Prove2me | Theorems.hex_1d.hex_87.Thm_SquareMaximality_Multigraph_LabeledMultigraph_eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero
-- name    : SquareMaximality.Multigraph.LabeledMultigraph.eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T12:59:02.266732+00:00
-- url     : https://prove2.me/theorems/1d87af8e-3da4-5f7e-b71d-a7f4cb9bc50f
-- title:
--   Labeled Multigraph: eq source or eq target of kirchhoff Incidence ne zero
-- statement:
--   The Labeled Multigraph construction uses the eq source or eq target of kirchhoff Incidence ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L63-L68
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Inputs/MatrixTreeProof.lean#L63-L68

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

theorem SquareMaximality.Multigraph.LabeledMultigraph.eq_source_or_eq_target_of_kirchhoffIncidence_ne_zero
    {v : V} {e : E} (h : G.kirchhoffIncidence v e ≠ 0) :
    v = G.kirchhoffSource e ∨ v = G.kirchhoffTarget e := by sorry
