-- Prove2me | solution 1 for SquareMaximality.Boundary.card_markedFaces_eq_vacancies_add_internalRuns
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:27:57.408155+00:00
-- url     : https://prove2.me/submissions/13f57636-3e1d-4037-9f32-b02d5cf26ac4

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Theorems.hex_bc.hex_3d.Thm_SquareMaximality_Boundary_occupiedLineEdges_add_vacancies_add_internalRuns
import Theorems.hex_f1.hex_b9.Thm_SquareMaximality_Boundary_card_encodedVacancies
import Theorems.hex_cf.hex_6b.Thm_SquareMaximality_Boundary_card_markedFaces_add_card_unmarkedFaces
import Theorems.hex_72.hex_90.Thm_SquareMaximality_Boundary_column_subset_line
import Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
import Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
import Theorems.hex_c5.hex_ee.Thm_SquareMaximality_Boundary_mem_column
import Theorems.hex_2d.hex_76.Thm_SquareMaximality_Boundary_mem_encodedVacancies
import Theorems.hex_c1.hex_55.Thm_SquareMaximality_Boundary_mem_grid
import Theorems.hex_91.hex_0a.Thm_SquareMaximality_Boundary_mem_horizontalSection
import Theorems.hex_a5.hex_78.Thm_SquareMaximality_Boundary_mem_rectangleWindow
import Theorems.hex_81.hex_a8.Thm_SquareMaximality_Boundary_mem_row
import Theorems.hex_94.hex_6d.Thm_SquareMaximality_Boundary_mem_runStarts
import Theorems.hex_5b.hex_c9.Thm_SquareMaximality_Boundary_ofNatPoint_fst
import Theorems.hex_5c.hex_e2.Thm_SquareMaximality_Boundary_ofNatPoint_mem_standardRectangle
import Theorems.hex_2e.hex_a6.Thm_SquareMaximality_Boundary_ofNatPoint_snd
import Theorems.hex_54.hex_7d.Thm_SquareMaximality_Boundary_row_subset_line
import Theorems.hex_cf.hex_56.Thm_SquareMaximality_Boundary_sum_card_rows
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_db.hex_d5.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_spanningTreeCount
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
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
attribute [local simp] SquareMaximality.Boundary.mem_rectangleWindow
attribute [local simp] SquareMaximality.Boundary.mem_row
attribute [local simp] SquareMaximality.Boundary.mem_runStarts
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_fst
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_mem_standardRectangle
attribute [local simp] SquareMaximality.Boundary.ofNatPoint_snd
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_spanningTreeCount
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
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


section
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open Windows
open Multigraph
private theorem cellulation_euler
    {R S : ℕ} {V : Finset LatticePoint}
    (c : GridCellulationCertificate R S V) :
    (occupiedVertices R S V).card + (unmarkedFaces R S V).card =
      (horizontalOccupiedEdges R S V).card +
        (verticalOccupiedEdges R S V).card + 1 := by
  classical
  have htree : c.tree.card + 1 = (occupiedVertices R S V).card := by
    simpa [OccupiedVertex] using c.spanning.card_edges_add_one
  have hfaces : Fintype.card {e : OccupiedEdge R S V // e ∉ c.tree} =
      (unmarkedFaces R S V).card := by
    rw [Fintype.card_congr c.cotreeEquiv]
    exact Fintype.card_coe _
  have hselected : Fintype.card {e : OccupiedEdge R S V // e ∈ c.tree} =
      c.tree.card := Fintype.card_coe _
  have hcomplement :
      Fintype.card {e : OccupiedEdge R S V // e ∉ c.tree} =
        Fintype.card (OccupiedEdge R S V) -
          Fintype.card {e : OccupiedEdge R S V // e ∈ c.tree} :=
    Fintype.card_subtype_compl (fun e : OccupiedEdge R S V => e ∈ c.tree)
  have hedges : Fintype.card (OccupiedEdge R S V) =
      (horizontalOccupiedEdges R S V).card +
        (verticalOccupiedEdges R S V).card := by
    simp [OccupiedEdge]
  have hle : c.tree.card ≤ Fintype.card (OccupiedEdge R S V) := by
    simpa using Finset.card_le_univ c.tree
  rw [hselected, hedges] at hcomplement
  omega
private theorem sum_card_columns (R S : ℕ) (V : Finset LatticePoint)
    (hV : V ⊆ grid R S) :
    (∑ x ∈ line R, (column S V x).card) = V.card := by
  classical
  let C : Finset (Σ _x : ℕ, ℕ) := (line R).sigma fun x => column S V x
  have hcard : C.card = V.card := by
    symm
    apply Finset.card_bij (fun z _ => ⟨z.1, z.2⟩)
    · intro z hz
      have hgrid := mem_grid.mp (hV hz)
      simp only [C, Finset.mem_sigma]
      exact ⟨mem_line.mpr hgrid.1, mem_column.mpr ⟨hgrid.2, hz⟩⟩
    · rintro z₁ hz₁ z₂ hz₂ h
      have hx : z₁.1 = z₂.1 := congrArg Sigma.fst h
      have hy : z₁.2 = z₂.2 := congrArg (fun z => z.2) h
      exact Prod.ext hx hy
    · rintro ⟨x, y⟩ h
      simp only [C, Finset.mem_sigma] at h
      exact ⟨(x, y), (mem_column.mp h.2).2, rfl⟩
  simpa [C] using hcard
private theorem card_horizontalOccupiedEdges_add
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hrows : ∀ y ≤ S, row R V y ≠ line R) :
    (horizontalOccupiedEdges R S V).card + V.card +
        horizontalInternalRunCount R S V = R * (S + 1) := by
  have heach : ∀ y ∈ line S,
      (occupiedLineEdgeStarts R (row R V y)).card + (row R V y).card +
          (internalRunStarts R (row R V y)).card = R := by
    intro y hy
    exact occupiedLineEdges_add_vacancies_add_internalRuns R (row R V y)
      (row_subset_line R V y) (hrows y (mem_line.mp hy))
  have hsum := Finset.sum_congr rfl heach
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_card_rows R S V hV] at hsum
  simpa [horizontalOccupiedEdges, horizontalInternalRunCount, line,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum
private theorem card_verticalOccupiedEdges_add
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hcols : ∀ x ≤ R, column S V x ≠ line S) :
    (verticalOccupiedEdges R S V).card + V.card +
        verticalInternalRunCount R S V = (R + 1) * S := by
  have heach : ∀ x ∈ line R,
      (occupiedLineEdgeStarts S (column S V x)).card + (column S V x).card +
          (internalRunStarts S (column S V x)).card = S := by
    intro x hx
    exact occupiedLineEdges_add_vacancies_add_internalRuns S (column S V x)
      (column_subset_line S V x) (hcols x (mem_line.mp hx))
  have hsum := Finset.sum_congr rfl heach
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_card_columns R S V hV] at hsum
  simpa [verticalOccupiedEdges, verticalInternalRunCount, line,
    Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hsum
private theorem card_occupiedVertices_add_vacancies
    {R S : ℕ} {V : Finset LatticePoint} (hV : V ⊆ grid R S) :
    (occupiedVertices R S V).card + V.card = (R + 1) * (S + 1) := by
  rw [occupiedVertices, Finset.card_sdiff_add_card_eq_card hV]
  simp [grid, line]
end Boundary
end SquareMaximality
end

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open Multigraph
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    (hV : V ⊆ grid R S)
    (hrows : ∀ y ≤ S, row R V y ≠ line R)
    (hcols : ∀ x ≤ R, column S V x ≠ line S)
    (hcell : GridCellulationCertificate R S V) :
    (markedFaces R S V).card = V.card +
      horizontalInternalRunCount R S V + verticalInternalRunCount R S V := by
  have hh := card_horizontalOccupiedEdges_add hV hrows
  have hv := card_verticalOccupiedEdges_add hV hcols
  have hvertices := card_occupiedVertices_add_vacancies hV
  have heuler := cellulation_euler hcell
  have hfaces := card_markedFaces_add_card_unmarkedFaces R S V
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at hh hv hvertices
  omega
end SquareMaximality.Boundary
