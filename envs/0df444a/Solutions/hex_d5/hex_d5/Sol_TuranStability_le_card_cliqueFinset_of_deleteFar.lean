-- Prove2me | solution 1 for TuranStability.le_card_cliqueFinset_of_deleteFar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T11:09:03.259547+00:00
-- url     : https://prove2.me/submissions/5dc454c2-8c61-4529-8f5d-d032744003bd

module
public import Mathlib
public import Definitions.hex_47.hex_5a.Def_TuranStability_StabilityGeneral
public import Definitions.hex_81.hex_9e.Def_TuranStability_Solution
public import Theorems.hex_d8.hex_45.Thm_TuranStability_CliqueRemoval_le_card_cliqueFinset_of_deleteFar


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open TuranStability
namespace TuranStability
theorem _root_.solution (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun H ↦ H.CliqueFree r) (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ r ≤ #(G.cliqueFinset r) :=
  _root_.CliqueRemoval.le_card_cliqueFinset_of_deleteFar r hε
end TuranStability
