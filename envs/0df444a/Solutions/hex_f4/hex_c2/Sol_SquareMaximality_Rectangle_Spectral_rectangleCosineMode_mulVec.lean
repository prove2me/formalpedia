-- Prove2me | solution 1 for SquareMaximality.Rectangle.Spectral.rectangleCosineMode_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:06:04.951209+00:00
-- url     : https://prove2.me/submissions/4e6b2b43-53e3-4266-b212-0db22807af89

import Definitions.hex_6e.hex_f1.Def_SquareMaximality_Rectangle_ProductInputs
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Definitions.hex_4b.hex_e9.Def_SquareMaximality_Rectangle_Spectral
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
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
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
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
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
section
set_option autoImplicit false
namespace SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
@[simp] private theorem rectangleTensorEquiv_tmul (a t : ℕ)
    (f : Fin a → ℝ) (g : Fin t → ℝ) (p : Fin a × Fin t) :
    rectangleTensorEquiv a t (f ⊗ₜ[ℝ] g) p = f p.1 * g p.2 := by
  simp [rectangleTensorEquiv, uncurryLinearEquiv, mul_comm]
private theorem rectangle_lapMatrix_mulVec_product (a t : ℕ)
    (f : Fin a → ℝ) (g : Fin t → ℝ) :
    (pathGraph a □ pathGraph t).lapMatrix ℝ *ᵥ
        (fun xy => f xy.1 * g xy.2) =
      fun xy =>
        ((pathGraph a).lapMatrix ℝ *ᵥ f) xy.1 * g xy.2 +
          f xy.1 * ((pathGraph t).lapMatrix ℝ *ᵥ g) xy.2 := by
  classical
  ext xy
  rw [lapMatrix_mulVec_apply, lapMatrix_mulVec_apply, lapMatrix_mulVec_apply,
    degree_boxProd, neighborFinset_boxProd]
  simp only [Finset.sum_disjUnion, Finset.sum_product, Finset.sum_singleton,
    Nat.cast_add, add_mul, SimpleGraph.degree, neighborFinset_eq_filter]
  ring_nf
  rw [Finset.mul_sum
      (Finset.univ.filter fun x => (pathGraph t).Adj xy.2 x) g (f xy.1),
    Finset.mul_sum
      (Finset.univ.filter fun x => (pathGraph a).Adj xy.1 x) f (g xy.2)]
  ring_nf
end
end SquareMaximality.Rectangle.Spectral
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Rectangle SquareMaximality.Rectangle.Spectral
open SimpleGraph
open Product
open Module
open scoped Matrix TensorProduct
noncomputable section
attribute [local instance] SquareMaximality.Rectangle.Spectral.pathAdjDecidable
attribute [local instance] SquareMaximality.Rectangle.Spectral.rectangleAdjDecidable
namespace SquareMaximality.Rectangle.Spectral
theorem _root_.solution {a t : ℕ} (ha : 0 < a) (ht : 0 < t)
    (jk : Fin a × Fin t) :
    (pathGraph a □ pathGraph t).lapMatrix ℝ *ᵥ rectangleCosineMode a t jk =
      eigenvalue a t jk.1 jk.2 • rectangleCosineMode a t jk := by
  change
    (pathGraph a □ pathGraph t).lapMatrix ℝ *ᵥ
        (fun xy => pathCosineMode a jk.1 xy.1 * pathCosineMode t jk.2 xy.2) = _
  rw [rectangle_lapMatrix_mulVec_product,
    pathCosineMode_mulVec ha jk.1, pathCosineMode_mulVec ht jk.2]
  ext xy
  simp only [Pi.smul_apply, smul_eq_mul]
  simp only [rectangleCosineMode, eigenvalue, pathEigenvalue]
  ring
end SquareMaximality.Rectangle.Spectral
