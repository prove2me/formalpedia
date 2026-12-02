-- Prove2me | solution 1 for SquareMaximality.Dual.squareBoundaryPrefixMultiplierOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:15:57.338935+00:00
-- url     : https://prove2.me/submissions/555be10f-cc5e-4a64-9e12-aec6f04d4aa0

import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
import Definitions.hex_5b.hex_f0.Def_SquareMaximality_Dual_TappPrefixBounds
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_ea.hex_4e.Thm_SquareMaximality_Boundary_closedPlacementCount_odd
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
import Theorems.hex_cb.hex_1c.Thm_SquareMaximality_Boundary_mem_walkMeetingStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_65.hex_34.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_le
import Theorems.hex_cf.hex_23.Thm_SquareMaximality_ClosedWalk_reflectAt_apply_of_lt
import Theorems.hex_b4.hex_b5.Thm_SquareMaximality_ClosedWalk_reflectAt_involutive
import Theorems.hex_c5.hex_a9.Thm_SquareMaximality_ClosedWalk_reflectXAt_involutive
import Theorems.hex_9a.hex_53.Thm_SquareMaximality_ClosedWalk_reflectXStep_involutive
import Theorems.hex_ad.hex_be.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_fst
import Theorems.hex_2c.hex_74.Thm_SquareMaximality_ClosedWalk_reflectXStep_vector_snd
import Theorems.hex_63.hex_37.Thm_SquareMaximality_ClosedWalk_signValue_not
import Theorems.hex_68.hex_59.Thm_SquareMaximality_ClosedWalk_wordEquivSignSets_apply
import Theorems.hex_1c.hex_78.Thm_SquareMaximality_Dual_card_boundedFace
import Theorems.hex_d1.hex_df.Thm_SquareMaximality_Dual_card_encodedPrimalVacancies
import Theorems.hex_30.hex_03.Thm_SquareMaximality_Dual_card_horizontalEdge
import Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
import Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
import Theorems.hex_d4.hex_f9.Thm_SquareMaximality_Dual_card_squareScanIndices
import Theorems.hex_7f.hex_7c.Thm_SquareMaximality_Dual_card_squareScanShift
import Theorems.hex_ff.hex_99.Thm_SquareMaximality_Dual_card_toPrimalVertices
import Theorems.hex_2d.hex_f4.Thm_SquareMaximality_Dual_card_verticalEdge
import Theorems.hex_95.hex_01.Thm_SquareMaximality_Dual_dualEdgeGraph_adj_iff
import Theorems.hex_43.hex_7c.Thm_SquareMaximality_Dual_finGridEquiv_apply
import Theorems.hex_d6.hex_a1.Thm_SquareMaximality_Dual_finPoint_finGridEquiv_symm
import Theorems.hex_01.hex_d6.Thm_SquareMaximality_Dual_horizontalAbove_eq_none_iff
import Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
import Theorems.hex_98.hex_69.Thm_SquareMaximality_Dual_key_lt_of_mem_wordsPrefixVertices
import Theorems.hex_e8.hex_30.Thm_SquareMaximality_Dual_mem_canonicalBoundaryPrimal
import Theorems.hex_2b.hex_94.Thm_SquareMaximality_Dual_mem_canonicalInteriorPrimal
import Theorems.hex_3d.hex_e0.Thm_SquareMaximality_Dual_mem_encodedPrimalVacancies
import Theorems.hex_cd.hex_ec.Thm_SquareMaximality_Dual_mem_toPrimalVertices
import Theorems.hex_de.hex_9e.Thm_SquareMaximality_Dual_mem_vacancyDualEdges
import Theorems.hex_86.hex_28.Thm_SquareMaximality_Dual_mem_wordsPrefixVertices_of_key_lt
import Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
import Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
import Theorems.hex_ef.hex_8f.Thm_SquareMaximality_Dual_rectanglePrimal_toSimpleGraph
import Theorems.hex_a1.hex_40.Thm_SquareMaximality_Dual_spanningForestCount_pos
import Theorems.hex_09.hex_d2.Thm_SquareMaximality_Dual_spanningRestrict_empty
import Theorems.hex_79.hex_d8.Thm_SquareMaximality_Dual_spanningRestrict_univ
import Theorems.hex_f5.hex_5b.Thm_SquareMaximality_Dual_squareGridCoord_apply
import Theorems.hex_0c.hex_83.Thm_SquareMaximality_Dual_squareGrid_le_faceLattice
import Theorems.hex_2d.hex_5d.Thm_SquareMaximality_Dual_squareScanCurrent_coord
import Theorems.hex_7e.hex_b5.Thm_SquareMaximality_Dual_vacancyDualEdges_empty
import Theorems.hex_1d.hex_03.Thm_SquareMaximality_Dual_verticalLeft_eq_none_iff
import Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
import Theorems.hex_e1.hex_2e.Thm_SquareMaximality_Dual_wordsPrefixGraph_card
import Theorems.hex_77.hex_65.Thm_SquareMaximality_Dual_wordsPrefixGraph_current_isIsolated
import Theorems.hex_f6.hex_38.Thm_SquareMaximality_Dual_wordsPrefixGraph_zero
import Theorems.hex_dd.hex_dc.Thm_SquareMaximality_Dual_wordsPrefixVertices_card
import Theorems.hex_3f.hex_d7.Thm_SquareMaximality_Dual_wordsPrefixVertices_zero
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
import Theorems.hex_cd.hex_97.Thm_SquareMaximality_Rectangle_Spectral_pathCosineBasis_apply
import Theorems.hex_e5.hex_9d.Thm_SquareMaximality_Rectangle_Spectral_rectangleCosineBasis_apply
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
attribute [local simp] SquareMaximality.Boundary.closedPlacementCount_odd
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
attribute [local simp] SquareMaximality.Boundary.mem_walkMeetingStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_le
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_apply_of_lt
attribute [local simp] SquareMaximality.ClosedWalk.reflectAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXAt_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_involutive
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_fst
attribute [local simp] SquareMaximality.ClosedWalk.reflectXStep_vector_snd
attribute [local simp] SquareMaximality.ClosedWalk.signValue_not
attribute [local simp] SquareMaximality.ClosedWalk.wordEquivSignSets_apply
attribute [local simp] SquareMaximality.Dual.card_boundedFace
attribute [local simp] SquareMaximality.Dual.card_encodedPrimalVacancies
attribute [local simp] SquareMaximality.Dual.card_horizontalEdge
attribute [local simp] SquareMaximality.Dual.card_rectangleDualVertex
attribute [local simp] SquareMaximality.Dual.card_rectangleEdge
attribute [local simp] SquareMaximality.Dual.card_squareScanIndices
attribute [local simp] SquareMaximality.Dual.card_squareScanShift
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
attribute [local simp] SquareMaximality.Dual.spanningRestrict_empty
attribute [local simp] SquareMaximality.Dual.spanningRestrict_univ
attribute [local simp] SquareMaximality.Dual.squareGridCoord_apply
attribute [local simp] SquareMaximality.Dual.squareScanCurrent_coord
attribute [local simp] SquareMaximality.Dual.vacancyDualEdges_empty
attribute [local simp] SquareMaximality.Dual.verticalLeft_eq_none_iff
attribute [local simp] SquareMaximality.Dual.verticalRight_eq_none_iff
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_card
attribute [local simp] SquareMaximality.Dual.wordsPrefixGraph_zero
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_card
attribute [local simp] SquareMaximality.Dual.wordsPrefixVertices_zero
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
attribute [local simp] SquareMaximality.Rectangle.Spectral.pathCosineBasis_apply
attribute [local simp] SquareMaximality.Rectangle.Spectral.rectangleCosineBasis_apply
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


section
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
noncomputable section
private theorem prefix_spanningForestCount_leafExtension
    {V : Type*} [Fintype V] {P : SimpleGraph V} {v a : V}
    (hva : v ≠ a) (hv : P.IsIsolated v) :
    spanningForestCount (leafExtension P v a) = spanningForestCount P := by
  rw [spanningForestCount, spanningForestCount]
  exact (Nat.card_congr (prefix_leafForestEquiv hva hv)).symm
private theorem prefix_wordsPrefixVertices_succ
    {V : Type*} [Fintype V] [DecidableEq V]
    (coord : V ↪ Boundary.LatticePoint)
    (k : ℕ) (hk : k < Fintype.card V) :
    wordsPrefixVertices coord (k + 1) =
      insert ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩)
        (wordsPrefixVertices coord k) := by
  classical
  ext w
  simp only [wordsPrefixVertices, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_insert]
  constructor
  · intro hw
    by_cases hwk :
        ((wordsOnPageOrderIso coord).toEquiv.symm w).1 < k
    · exact Or.inr hwk
    · left
      have hval : ((wordsOnPageOrderIso coord).toEquiv.symm w).1 = k := by
        omega
      have hfin : (wordsOnPageOrderIso coord).toEquiv.symm w = ⟨k, hk⟩ :=
        Fin.ext hval
      calc
        w = (wordsOnPageOrderIso coord).toEquiv
            ((wordsOnPageOrderIso coord).toEquiv.symm w) :=
          ((wordsOnPageOrderIso coord).toEquiv.apply_symm_apply w).symm
        _ = (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩ :=
          congrArg (wordsOnPageOrderIso coord).toEquiv hfin
  · rintro (rfl | hw)
    · rw [(wordsOnPageOrderIso coord).toEquiv.symm_apply_apply]
      change k < k + 1
      omega
    · omega
private theorem prefix_wordsPrefixGraph_succ_eq_leafExtension
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V) (a : V)
    (haOld : a ∈ wordsPrefixVertices coord k)
    (hva : G.Adj
      ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) a)
    (hunique : ∀ w, w ∈ wordsPrefixVertices coord k →
      G.Adj ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) w → w = a) :
    wordsPrefixGraph G coord (k + 1) =
      leafExtension (wordsPrefixGraph G coord k)
        ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) a := by
  classical
  let v := (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩
  have hsucc := prefix_wordsPrefixVertices_succ coord k hk
  ext x y
  change (G.Adj x y ∧ x ∈ wordsPrefixVertices coord (k + 1) ∧
      y ∈ wordsPrefixVertices coord (k + 1)) ↔
    (G.Adj x y ∧ x ∈ wordsPrefixVertices coord k ∧
        y ∈ wordsPrefixVertices coord k) ∨
      (SimpleGraph.edge v a).Adj x y
  constructor
  · rintro ⟨hGxy, hx, hy⟩
    rw [hsucc] at hx hy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hxOld <;> rcases hy with rfl | hyOld
    · exact (G.loopless.irrefl _ hGxy).elim
    · have hya : y = a := hunique y hyOld hGxy
      subst y
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inl ⟨rfl, rfl⟩, hva.ne⟩
    · have hxa : x = a := hunique x hxOld hGxy.symm
      subst x
      apply Or.inr
      rw [SimpleGraph.edge_adj]
      exact ⟨Or.inr ⟨rfl, rfl⟩, hva.ne.symm⟩
    · exact Or.inl ⟨hGxy, hxOld, hyOld⟩
  · intro hxy
    rcases hxy with hOld | hEdge
    · exact ⟨hOld.1,
        hsucc.symm ▸ Finset.mem_insert_of_mem hOld.2.1,
        hsucc.symm ▸ Finset.mem_insert_of_mem hOld.2.2⟩
    · rcases (SimpleGraph.edge_adj v a x y).mp hEdge with
        ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
      · exact ⟨hva,
          hsucc.symm ▸ Finset.mem_insert_self _ _,
          hsucc.symm ▸ Finset.mem_insert_of_mem haOld⟩
      · exact ⟨hva.symm,
          hsucc.symm ▸ Finset.mem_insert_of_mem haOld,
          hsucc.symm ▸ Finset.mem_insert_self _ _⟩
private theorem prefix_wordsPrefixGraph_succ_eq_self
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (coord : V ↪ Boundary.LatticePoint) (k : ℕ)
    (hk : k < Fintype.card V)
    (hnone : ∀ w, w ∈ wordsPrefixVertices coord k →
      ¬ G.Adj ((wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩) w) :
    wordsPrefixGraph G coord (k + 1) = wordsPrefixGraph G coord k := by
  classical
  let v := (wordsOnPageOrderIso coord).toEquiv ⟨k, hk⟩
  have hsucc := prefix_wordsPrefixVertices_succ coord k hk
  ext x y
  change (G.Adj x y ∧ x ∈ wordsPrefixVertices coord (k + 1) ∧
      y ∈ wordsPrefixVertices coord (k + 1)) ↔
    G.Adj x y ∧ x ∈ wordsPrefixVertices coord k ∧
      y ∈ wordsPrefixVertices coord k
  constructor
  · rintro ⟨hGxy, hx, hy⟩
    rw [hsucc] at hx hy
    simp only [Finset.mem_insert] at hx hy
    rcases hx with rfl | hxOld <;> rcases hy with rfl | hyOld
    · exact (G.loopless.irrefl _ hGxy).elim
    · exact (hnone y hyOld hGxy).elim
    · exact (hnone x hxOld hGxy.symm).elim
    · exact ⟨hGxy, hxOld, hyOld⟩
  · rintro ⟨hGxy, hx, hy⟩
    exact ⟨hGxy,
      hsucc.symm ▸ Finset.mem_insert_of_mem hx,
      hsucc.symm ▸ Finset.mem_insert_of_mem hy⟩
private theorem prefix_earlier_lattice_neighbor
    (p w : Boundary.LatticePoint)
    (hadj : Boundary.faceLattice.Adj p w)
    (hkey : wordsOnPageKey w < wordsOnPageKey p) :
    w = (p.1 - 1, p.2) ∨ w = (p.1, p.2 + 1) := by
  rcases p with ⟨px, py⟩
  rcases w with ⟨wx, wy⟩
  have hstep := (Boundary.faceLattice_adj_iff_step
    (px, py) (wx, wy)).mp hadj
  simp only [Boundary.latticePointToPoint,
    ClosedWalk.Step.vector_east, ClosedWalk.Step.vector_west,
    ClosedWalk.Step.vector_north, ClosedWalk.Step.vector_south,
    Prod.mk_sub_mk, Prod.mk.injEq] at hstep
  simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex] at hkey
  rcases hstep with hstep | hstep | hstep | hstep
  · right
    apply Prod.ext <;> omega
  · left
    apply Prod.ext <;> omega
  · right
    apply Prod.ext <;> omega
  · left
    apply Prod.ext <;> omega
end
end Dual
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution :
    SquareBoundaryPrefixMultiplierOne := by
  intro n k hk
  let p : Fin n × Fin n :=
    (wordsOnPageOrderIso (squareGridCoord n)).toEquiv ⟨k, hk⟩
  change p.1.1 = 0 ∨ p.2.1 + 1 = n →
    wordsPrefixMultiplier (squareGrid n) (squareGridCoord n) k = 1
  intro hboundary
  rcases hboundary with hleft | htop
  · by_cases hpy : p.2.1 + 1 < n
    · let a : Fin n × Fin n := squareStepNE p hpy
      have haOld : a ∈ wordsPrefixVertices (squareGridCoord n) k := by
        apply mem_wordsPrefixVertices_of_key_lt (squareGridCoord n) k hk
        change wordsOnPageKey (p.1.1, p.2.1 + 1) <
          wordsOnPageKey (p.1.1, p.2.1)
        simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex]
        exact Or.inl (by omega)
      have hva : (squareGrid n).Adj p a := by
        rw [squareGrid, rectanglePrimal_toSimpleGraph]
        right
        constructor
        · rw [SimpleGraph.pathGraph_adj]
          left
          simp [a, squareStepNE]
        · rfl
      have hunique : ∀ w,
          w ∈ wordsPrefixVertices (squareGridCoord n) k →
          (squareGrid n).Adj p w → w = a := by
        intro w hw hpw
        have hkey := key_lt_of_mem_wordsPrefixVertices
          (squareGridCoord n) k hk w hw
        have hlat : Boundary.faceLattice.Adj
            (squareGridCoord n p) (squareGridCoord n w) :=
          squareGrid_le_faceLattice n hpw
        rcases prefix_earlier_lattice_neighbor
            (squareGridCoord n p) (squareGridCoord n w) hlat hkey with
          hwest | hnorth
        · have hwp : w = p := by
            apply (squareGridCoord n).injective
            simpa [hleft] using hwest
          subst w
          exact (lt_irrefl _ hkey).elim
        · apply (squareGridCoord n).injective
          simpa [a, squareStepNE] using hnorth
      have hgraph := prefix_wordsPrefixGraph_succ_eq_leafExtension
        (squareGrid n) (squareGridCoord n) k hk a haOld hva hunique
      have hiso := wordsPrefixGraph_current_isIsolated
        (squareGrid n) (squareGridCoord n) k hk
      have hpa : p ≠ a := by
        intro hpa
        have heq := congrArg (fun q : Fin n × Fin n ↦ q.2.1) hpa
        simp only [a, squareStepNE] at heq
        omega
      have hcount := prefix_spanningForestCount_leafExtension hpa hiso
      have hpos :
          (spanningForestCount
            (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k) : ℝ) ≠ 0 := by
        exact_mod_cast (spanningForestCount_pos
          (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k)).ne'
      rw [wordsPrefixMultiplier, hgraph, hcount, div_self hpos]
    · have htop' : p.2.1 + 1 = n := by omega
      have hnone : ∀ w,
          w ∈ wordsPrefixVertices (squareGridCoord n) k →
          ¬ (squareGrid n).Adj p w := by
        intro w hw hpw
        have hkey := key_lt_of_mem_wordsPrefixVertices
          (squareGridCoord n) k hk w hw
        have hlat : Boundary.faceLattice.Adj
            (squareGridCoord n p) (squareGridCoord n w) :=
          squareGrid_le_faceLattice n hpw
        rcases prefix_earlier_lattice_neighbor
            (squareGridCoord n p) (squareGridCoord n w) hlat hkey with
          hwest | hnorth
        · have hwp : w = p := by
            apply (squareGridCoord n).injective
            simpa [hleft] using hwest
          subst w
          exact (lt_irrefl _ hkey).elim
        · have heq := congrArg Prod.snd hnorth
          simp only [squareGridCoord_apply] at heq
          omega
      have hgraph := prefix_wordsPrefixGraph_succ_eq_self
        (squareGrid n) (squareGridCoord n) k hk hnone
      have hpos :
          (spanningForestCount
            (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k) : ℝ) ≠ 0 := by
        exact_mod_cast (spanningForestCount_pos
          (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k)).ne'
      rw [wordsPrefixMultiplier, hgraph, div_self hpos]
  · by_cases hpx : 0 < p.1.1
    · let a : Fin n × Fin n := squareStepSW p hpx
      have haOld : a ∈ wordsPrefixVertices (squareGridCoord n) k := by
        apply mem_wordsPrefixVertices_of_key_lt (squareGridCoord n) k hk
        change wordsOnPageKey (p.1.1 - 1, p.2.1) <
          wordsOnPageKey (p.1.1, p.2.1)
        simp only [wordsOnPageKey, Prod.Lex.lt_iff, ofLex_toLex]
        exact Or.inr ⟨trivial, by omega⟩
      have hva : (squareGrid n).Adj p a := by
        rw [squareGrid, rectanglePrimal_toSimpleGraph]
        left
        constructor
        · rw [SimpleGraph.pathGraph_adj]
          right
          simp [a, squareStepSW]
          omega
        · rfl
      have hunique : ∀ w,
          w ∈ wordsPrefixVertices (squareGridCoord n) k →
          (squareGrid n).Adj p w → w = a := by
        intro w hw hpw
        have hkey := key_lt_of_mem_wordsPrefixVertices
          (squareGridCoord n) k hk w hw
        have hlat : Boundary.faceLattice.Adj
            (squareGridCoord n p) (squareGridCoord n w) :=
          squareGrid_le_faceLattice n hpw
        rcases prefix_earlier_lattice_neighbor
            (squareGridCoord n p) (squareGridCoord n w) hlat hkey with
          hwest | hnorth
        · apply (squareGridCoord n).injective
          simpa [a, squareStepSW] using hwest
        · have heq := congrArg Prod.snd hnorth
          simp only [squareGridCoord_apply] at heq
          omega
      have hgraph := prefix_wordsPrefixGraph_succ_eq_leafExtension
        (squareGrid n) (squareGridCoord n) k hk a haOld hva hunique
      have hiso := wordsPrefixGraph_current_isIsolated
        (squareGrid n) (squareGridCoord n) k hk
      have hpa : p ≠ a := by
        intro hpa
        have heq := congrArg (fun q : Fin n × Fin n ↦ q.1.1) hpa
        simp only [a, squareStepSW] at heq
        omega
      have hcount := prefix_spanningForestCount_leafExtension hpa hiso
      have hpos :
          (spanningForestCount
            (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k) : ℝ) ≠ 0 := by
        exact_mod_cast (spanningForestCount_pos
          (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k)).ne'
      rw [wordsPrefixMultiplier, hgraph, hcount, div_self hpos]
    · have hleft : p.1.1 = 0 := Nat.eq_zero_of_not_pos hpx
      have hnone : ∀ w,
          w ∈ wordsPrefixVertices (squareGridCoord n) k →
          ¬ (squareGrid n).Adj p w := by
        intro w hw hpw
        have hkey := key_lt_of_mem_wordsPrefixVertices
          (squareGridCoord n) k hk w hw
        have hlat : Boundary.faceLattice.Adj
            (squareGridCoord n p) (squareGridCoord n w) :=
          squareGrid_le_faceLattice n hpw
        rcases prefix_earlier_lattice_neighbor
            (squareGridCoord n p) (squareGridCoord n w) hlat hkey with
          hwest | hnorth
        · have hwp : w = p := by
            apply (squareGridCoord n).injective
            simpa [hleft] using hwest
          subst w
          exact (lt_irrefl _ hkey).elim
        · have heq := congrArg Prod.snd hnorth
          simp only [squareGridCoord_apply] at heq
          omega
      have hgraph := prefix_wordsPrefixGraph_succ_eq_self
        (squareGrid n) (squareGridCoord n) k hk hnone
      have hpos :
          (spanningForestCount
            (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k) : ℝ) ≠ 0 := by
        exact_mod_cast (spanningForestCount_pos
          (wordsPrefixGraph (squareGrid n) (squareGridCoord n) k)).ne'
      rw [wordsPrefixMultiplier, hgraph, div_self hpos]
end SquareMaximality.Dual
