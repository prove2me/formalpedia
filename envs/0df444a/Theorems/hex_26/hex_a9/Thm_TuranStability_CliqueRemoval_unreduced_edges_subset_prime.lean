-- Prove2me | Theorems.hex_26.hex_a9.Thm_TuranStability_CliqueRemoval_unreduced_edges_subset_prime
-- name    : TuranStability.CliqueRemoval.unreduced_edges_subset_prime
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T11:04:57.568209+00:00
-- url     : https://prove2.me/theorems/26a9e702-7479-5876-bcb7-cf9beec7b42c
-- title:
--   Clique Removal: unreduced edges subset prime
-- statement:
--   Generalisation of `SimpleGraph.unreduced_edges_subset` to arbitrary parameters.
--
--   Source: https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L57-L73
-- source:
--   https://github.com/jtraverso/turan-stability/blob/3eb99033cc931add291781f77b7446dcba8f5f9d/StabilityLib/CliqueRemoval.lean#L57-L73

module
public import Mathlib
public import Definitions.hex_92.hex_87.Def_TuranStability_CliqueCounting
public import Definitions.hex_25.hex_ed.Def_TuranStability_CliqueRemoval
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueRemoval
variable {α : Type*} [DecidableEq α] [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]
  {P : Finpartition (univ : Finset α)}

theorem TuranStability.CliqueRemoval.unreduced_edges_subset_prime {η δ : ℝ} :
    (univ ×ˢ univ).filter (fun (x, y) ↦ G.Adj x y ∧ ¬ (G.regularityReduced P η δ).Adj x y) ⊆
      (P.nonUniforms G η).biUnion (fun (U, V) ↦ U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G δ).biUnion fun (U, V) ↦ G.interedges U V := by sorry

alias «CliqueRemoval».«unreduced_edges_subset'» := TuranStability.CliqueRemoval.unreduced_edges_subset_prime
