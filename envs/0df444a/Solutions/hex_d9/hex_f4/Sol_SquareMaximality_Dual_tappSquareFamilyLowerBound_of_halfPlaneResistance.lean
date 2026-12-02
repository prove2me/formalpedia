-- Prove2me | solution 1 for SquareMaximality.Dual.tappSquareFamilyLowerBound_of_halfPlaneResistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T13:25:05.201642+00:00
-- url     : https://prove2.me/submissions/d5bec697-c175-443e-a967-fee2b341c806

import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_30.hex_4b.Def_SquareMaximality_Rectangle_Entropy
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_c2.hex_17.Def_SquareMaximality_Dual_TappResistance
import Theorems.hex_eb.hex_56.Thm_SquareMaximality_Dual_spanningForestCount_eq_treeCount
import Theorems.hex_09.hex_d2.Thm_SquareMaximality_Dual_spanningRestrict_empty
import Theorems.hex_79.hex_d8.Thm_SquareMaximality_Dual_spanningRestrict_univ
import Theorems.hex_3f.hex_d7.Thm_SquareMaximality_Dual_wordsPrefixVertices_zero
import Theorems.hex_dd.hex_dc.Thm_SquareMaximality_Dual_wordsPrefixVertices_card
import Theorems.hex_f6.hex_38.Thm_SquareMaximality_Dual_wordsPrefixGraph_zero
import Theorems.hex_e1.hex_2e.Thm_SquareMaximality_Dual_wordsPrefixGraph_card
import Theorems.hex_71.hex_53.Thm_SquareMaximality_Dual_wordsPrefixMultiplier_one_le
import Theorems.hex_ea.hex_6e.Thm_SquareMaximality_Dual_HalfPlaneResistanceBound_square_multiplier
import Theorems.hex_fb.hex_b7.Thm_SquareMaximality_Dual_product_prefixMultipliers
import Theorems.hex_4c.hex_82.Thm_SquareMaximality_Dual_unitSquareSEVertex_coord
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_77.hex_46.Thm_SquareMaximality_Boundary_mem_interiorComponent
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
import Theorems.hex_d1.hex_df.Thm_SquareMaximality_Dual_card_encodedPrimalVacancies
import Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
import Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
import Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
import Theorems.hex_ff.hex_99.Thm_SquareMaximality_Dual_card_toPrimalVertices
import Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
import Theorems.hex_95.hex_01.Thm_SquareMaximality_Dual_dualEdgeGraph_adj_iff
import Theorems.hex_43.hex_7c.Thm_SquareMaximality_Dual_finGridEquiv_apply
import Theorems.hex_d6.hex_a1.Thm_SquareMaximality_Dual_finPoint_finGridEquiv_symm
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
import Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
import Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
import Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_2a.hex_4b.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_apply
import Theorems.hex_83.hex_98.Thm_SquareMaximality_Multigraph_LabeledMultigraph_adjacencyMatrix_diagonal
import Theorems.hex_87.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_card_spanningTrees
import Theorems.hex_cb.hex_c9.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_empty
import Theorems.hex_72.hex_3a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contractWithLoops_ends
import Theorems.hex_bb.hex_15.Thm_SquareMaximality_Multigraph_LabeledMultigraph_contract_edge_coe_not_loop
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
import Theorems.hex_22.hex_c1.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_ends
import Theorems.hex_64.hex_11.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mapVertices_isLink
import Theorems.hex_0d.hex_38.Thm_SquareMaximality_Multigraph_LabeledMultigraph_mem_unionEdgeBlocks
import Theorems.hex_0b.hex_46.Thm_SquareMaximality_Multigraph_LabeledMultigraph_reducedLaplacian_apply
import Theorems.hex_0a.hex_5a.Thm_SquareMaximality_Multigraph_LabeledMultigraph_spanningTreesContaining_empty
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
import Theorems.hex_66.hex_93.Thm_SquareMaximality_Windows_mem_internalRunStarts
import Theorems.hex_5f.hex_c0.Thm_SquareMaximality_Windows_mem_intervalComponent
import Theorems.hex_23.hex_b9.Thm_SquareMaximality_Windows_mem_line
import Theorems.hex_7a.hex_82.Thm_SquareMaximality_Windows_mem_meetingWindowStarts
import Theorems.hex_fc.hex_17.Thm_SquareMaximality_Windows_mem_rightBoundaryRun
import Theorems.hex_80.hex_b6.Thm_SquareMaximality_Windows_mem_validWindowStarts
import Theorems.hex_a3.hex_bf.Thm_SquareMaximality_Windows_mem_window
import Theorems.hex_fe.hex_2d.Thm_SquareMaximality_inducedGrid_adj
import Theorems.hex_f4.hex_58.Thm_SquareMaximality_inducedGrid_adj_iff
import Theorems.hex_e5.hex_d1.Thm_SquareMaximality_inducedGrid_vertex_card
import Theorems.hex_c3.hex_02.Thm_SquareMaximality_rectangle_card
import Theorems.hex_a0.hex_65.Thm_SquareMaximality_squareLattice_adj
import Theorems.hex_e5.hex_4e.Thm_SquareMaximality_translateFinset_rectangle_to_origin
attribute [local simp] SquareMaximality.Boundary.card_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.det_fourIminusAdjacency_empty
attribute [local simp] SquareMaximality.Boundary.faceGraph_adj_iff
attribute [local simp] SquareMaximality.Boundary.mem_column
attribute [local simp] SquareMaximality.Boundary.mem_encodedVacancies
attribute [local simp] SquareMaximality.Boundary.mem_grid
attribute [local simp] SquareMaximality.Boundary.mem_horizontalSection
attribute [local simp] SquareMaximality.Boundary.mem_interiorComponent
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Dual.card_boundedFace
attribute [local simp] SquareMaximality.Dual.card_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.card_horizontalEdge
attribute [local simp] SquareMaximality.Dual.card_rectangleDualVertex
attribute [local simp] SquareMaximality.Dual.card_rectangleEdge
attribute [local simp] SquareMaximality.Dual.card_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.card_verticalEdge
attribute [local simp] SquareMaximality.Dual.dualEdgeGraph_adj_iff
attribute [local simp] SquareMaximality.Dual.finGridEquiv_apply
attribute [local simp] SquareMaximality.Dual.finPoint_finGridEquiv_symm
attribute [local simp] SquareMaximality.Dual.horizontalAbove_eq_none_iff
attribute [local simp] SquareMaximality.Dual.horizontalBelow_eq_none_iff
attribute [local simp] SquareMaximality.Dual.mem_canonicalBoundaryPrimal
attribute [local simp] SquareMaximality.Dual.mem_canonicalInteriorPrimal
attribute [local simp] SquareMaximality.Dual.mem_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.mem_toPrimalVertices
attribute [local simp] SquareMaximality.Dual.mem_vacancyDualEdges
attribute [local simp] SquareMaximality.Dual.rectangleDual_horizontal_ends
attribute [local simp] SquareMaximality.Dual.rectangleDual_vertical_ends
attribute [local simp] SquareMaximality.Dual.vacancyDualEdges_empty
attribute [local simp] SquareMaximality.Dual.verticalLeft_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalRight_eq_none_iff
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_diagonal
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.card_spanningTrees
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.contractWithLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.contract_edge_coe_not_loop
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
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.mem_unionEdgeBlocks
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.spanningTreesContaining_empty
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj
attribute [local simp] SquareMaximality.Windows.mem_internalRunStarts
attribute [local simp] SquareMaximality.Windows.mem_intervalComponent
attribute [local simp] SquareMaximality.Windows.mem_line
attribute [local simp] SquareMaximality.Windows.mem_meetingWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_rightBoundaryRun
attribute [local simp] SquareMaximality.Windows.mem_validWindowStarts
attribute [local simp] SquareMaximality.Windows.mem_window
attribute [local simp] SquareMaximality.inducedGrid_adj
attribute [local simp] SquareMaximality.inducedGrid_adj_iff
attribute [local simp] SquareMaximality.inducedGrid_vertex_card
attribute [local simp] SquareMaximality.rectangle_card
attribute [local simp] SquareMaximality.squareLattice_adj
attribute [local simp] SquareMaximality.translateFinset_rectangle_to_origin


attribute [local simp] SquareMaximality.Dual.spanningRestrict_empty
attribute [local simp] SquareMaximality.Dual.spanningRestrict_univ
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_zero
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_card
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_zero
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_card

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open scoped BigOperators
namespace SquareMaximality.Dual
theorem _root_.solution
    {κ : ℝ} (hres : HalfPlaneResistanceBound κ) :
    TappSquareFamilyLowerBound κ := by
  intro V _ H coord squares hLattice hconn hsquares
  classical
  let n := Fintype.card V
  let e := (wordsOnPageOrderIso coord).toEquiv
  let index : V → ℕ := fun v => (e.symm v).1
  let squareVertex : ↑squares → V := fun z =>
    unitSquareSEVertex (hsquares z.1 z.2)
  let squareIndex : ↑squares → ℕ := fun z => index (squareVertex z)
  let marked : Finset ℕ := squares.attach.image squareIndex
  have hindex_injective : Function.Injective index := by
    intro v w hvw
    apply e.symm.injective
    apply Fin.ext
    exact hvw
  have hsquareVertex_injective : Function.Injective squareVertex := by
    intro z w hzw
    have hcoord := congrArg coord hzw
    simp only [squareVertex] at hcoord
    rw [unitSquareSEVertex_coord, unitSquareSEVertex_coord] at hcoord
    have hx' := congrArg (@Prod.fst ℕ ℕ) hcoord
    have hy' := congrArg (@Prod.snd ℕ ℕ) hcoord
    have hx : z.1.1 = w.1.1 := Nat.add_right_cancel hx'
    have hy : z.1.2 = w.1.2 := hy'
    exact Subtype.ext (Prod.ext hx hy)
  have hsquareIndex_injective : Function.Injective squareIndex :=
    hindex_injective.comp hsquareVertex_injective
  have hmarkedSubset : marked ⊆ Finset.range n := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨z, _hz, rfl⟩
    apply Finset.mem_range.mpr
    exact (e.symm (squareVertex z)).2
  have hfactor (k : ℕ) (hk : k ∈ Finset.range n) :
      (if k ∈ marked then Real.exp κ else 1) ≤
        wordsPrefixMultiplier H coord k := by
    split_ifs with hkm
    · rcases Finset.mem_image.mp hkm with ⟨z, _hz, hzIndex⟩
      apply hres.square_multiplier H coord k (Finset.mem_range.mp hk)
        z.1 hLattice (hsquares z.1 z.2)
      have hindex : index (squareVertex z) = k := by
        exact hzIndex
      have hev : e ⟨k, Finset.mem_range.mp hk⟩ = squareVertex z := by
        have hfin : (⟨k, Finset.mem_range.mp hk⟩ :
            Fin (Fintype.card V)) = e.symm (squareVertex z) := by
          apply Fin.ext
          exact hindex.symm
        exact (congrArg e hfin).trans (e.apply_symm_apply (squareVertex z))
      rw [hev]
      exact unitSquareSEVertex_coord (hsquares z.1 z.2)
    · exact wordsPrefixMultiplier_one_le H coord k
  have hprod := Finset.prod_le_prod (fun k hk => by
      split_ifs <;> positivity)
    (fun k hk => hfactor k hk)
  have hmarkedCard : marked.card = squares.card := by
    change (squares.attach.image squareIndex).card = squares.card
    rw [Finset.card_image_iff.mpr hsquareIndex_injective.injOn]
    simp
  calc
    Real.exp (κ * squares.card) = (Real.exp κ) ^ squares.card := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    _ = (Real.exp κ) ^ marked.card := by rw [hmarkedCard]
    _ = ∏ k ∈ Finset.range n,
        (if k ∈ marked then Real.exp κ else 1) := by
      rw [Finset.prod_ite_mem]
      rw [Finset.inter_eq_right.mpr hmarkedSubset]
      simp
    _ ≤ ∏ k ∈ Finset.range n, wordsPrefixMultiplier H coord k := hprod
    _ = spanningForestCount H := product_prefixMultipliers H coord
    _ = treeCount H := by
      exact_mod_cast spanningForestCount_eq_treeCount hconn
end SquareMaximality.Dual
