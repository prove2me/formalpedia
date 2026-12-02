-- Prove2me | Theorems.hex_33.hex_b7.Thm_SquareMaximality_Dual_selectedCutLabels_card_even
-- name    : SquareMaximality.Dual.selectedCutLabels_card_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:56:33.65622+00:00
-- url     : https://prove2.me/theorems/33b730d6-6989-5253-b8c6-69348395af2e
-- title:
--   Dual: selected Cut Labels card even
-- statement:
--   Labelled handshaking restricted to a vertex set: if every selected
--   labelled degree is even, then the selected cut has even cardinality.  This
--   form deliberately retains parallel labels.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3647-L3685
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/PlanarComplement.lean#L3647-L3685

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype

theorem SquareMaximality.Dual.selectedCutLabels_card_even
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]
    (G : LabeledMultigraph V E) (B : Finset E) (C : Set V)
    (hloop : ∀ e ∈ B, ¬G.IsLoop e)
    (heven : ∀ v, Even (Nat.card (SelectedIncidentLabels G B v))) :
    Even ((B ∩ cutLabels G C).card) := by sorry
