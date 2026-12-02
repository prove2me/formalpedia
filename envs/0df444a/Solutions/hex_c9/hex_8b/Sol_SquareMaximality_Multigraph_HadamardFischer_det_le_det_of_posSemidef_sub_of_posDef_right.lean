-- Prove2me | solution 1 for SquareMaximality.Multigraph.HadamardFischer.det_le_det_of_posSemidef_sub_of_posDef_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:31:13.620435+00:00
-- url     : https://prove2.me/submissions/875c4860-fc43-4103-8e0c-c3448de835ad

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
import Theorems.hex_8a.hex_e7.Thm_SquareMaximality_Multigraph_HadamardFischer_det_le_one_of_posSemidef_one_sub
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
import Theorems.hex_f1.hex_93.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_adjacencyMultiplicity
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_19.hex_f8.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_degree
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_a4.hex_1e.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_laplacian
import Theorems.hex_fe.hex_35.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_reducedLaplacian
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_ba.hex_bb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_apply
import Theorems.hex_60.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_laplacian_diagonal
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_0a.hex_5a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningTreesContaining_empty
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.card_spanningTrees
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_adjacencyMultiplicity
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_degree
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_laplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_reducedLaplacian
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.laplacian_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.spanningTreesContaining_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj



set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Multigraph
open SquareMaximality.Multigraph.HadamardFischer
open scoped BigOperators Matrix MatrixOrder
namespace SquareMaximality.Multigraph.HadamardFischer
theorem _root_.solution
    {n : Type*} [Fintype n] [DecidableEq n]
    {A D : Matrix n n ℝ} (hA : A.PosSemidef)
    (hSub : (D - A).PosSemidef) (hD : D.PosDef) :
    Matrix.det A ≤ Matrix.det D := by
  let P : Matrix n n ℝ := CFC.sqrt D
  have hDnonneg : 0 ≤ D := hD.posSemidef.nonneg
  have hPsq : P * P = D := by
    simpa only [P, pow_two] using CFC.sq_sqrt D hDnonneg
  have hPunit : IsUnit P := by
    exact (CFC.isUnit_sqrt_iff D hDnonneg).mpr hD.isUnit
  letI : Invertible P := hPunit.invertible
  let Q : Matrix n n ℝ := P⁻¹
  have hPstar : Pᴴ = P := by
    have h := (CFC.sqrt_nonneg D).star_eq
    rw [Matrix.star_eq_conjTranspose] at h
    exact h
  have hQstar : Qᴴ = Q := by
    simp only [Q, Matrix.conjTranspose_nonsing_inv, hPstar]
  have hQP : Q * P = 1 := by
    exact Matrix.inv_mul_of_invertible P
  have hPQ : P * Q = 1 := by
    exact Matrix.mul_inv_of_invertible P
  let T : Matrix n n ℝ := Q * A * Q
  have hT : T.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same Q
    simpa only [T, hQstar] using h
  have hQDQ : Qᴴ * D * Q = 1 := by
    calc
      Qᴴ * D * Q = Q * (P * P) * Q := by rw [hQstar, hPsq]
      _ = (Q * P) * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP, hPQ, one_mul]
  have hOneSub : (1 - T).PosSemidef := by
    have h := hSub.conjTranspose_mul_mul_same Q
    have heq : Qᴴ * (D - A) * Q = 1 - T := by
      calc
        Qᴴ * (D - A) * Q = Qᴴ * D * Q - Qᴴ * A * Q := by
          noncomm_ring
        _ = 1 - T := by rw [hQDQ]; simp only [T, hQstar]
    rwa [heq] at h
  have hTle : Matrix.det T ≤ 1 :=
    det_le_one_of_posSemidef_one_sub hT hOneSub
  have hPTP : P * T * P = A := by
    dsimp only [T]
    calc
      P * (Q * A * Q) * P = (P * Q) * A * (Q * P) := by
        simp only [Matrix.mul_assoc]
      _ = A := by rw [hPQ, hQP, one_mul, mul_one]
  have hdet : Matrix.det A = Matrix.det D * Matrix.det T := by
    calc
      Matrix.det A = Matrix.det (P * T * P) :=
        congrArg Matrix.det hPTP.symm
      _ = Matrix.det P * Matrix.det T * Matrix.det P := by
        rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Matrix.det P * Matrix.det P) * Matrix.det T := by ring
      _ = Matrix.det (P * P) * Matrix.det T := by
        congr 1
        exact (Matrix.det_mul P P).symm
      _ = Matrix.det D * Matrix.det T := by rw [hPsq]
  rw [hdet]
  simpa using mul_le_mul_of_nonneg_left hTle hD.det_pos.le
end SquareMaximality.Multigraph.HadamardFischer
