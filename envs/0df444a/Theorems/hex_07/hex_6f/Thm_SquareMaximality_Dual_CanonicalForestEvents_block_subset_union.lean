-- Prove2me | Theorems.hex_07.hex_6f.Thm_SquareMaximality_Dual_CanonicalForestEvents_block_subset_union
-- name    : SquareMaximality.Dual.CanonicalForestEvents.block_subset_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:29:42.741509+00:00
-- url     : https://prove2.me/theorems/076f2574-0cba-5701-b749-c704a888a210
-- title:
--   Canonical Forest Events: block subset union
-- statement:
--   The Canonical Forest Events construction uses the block subset union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L56-L59
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean#L56-L59

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open SquareMaximality.Dual.CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}

theorem SquareMaximality.Dual.CanonicalForestEvents.block_subset_union (d : CanonicalForestEvents A R S) (i) :
    d.block i ⊆ Multigraph.LabeledMultigraph.unionEdgeBlocks d.block := by sorry
