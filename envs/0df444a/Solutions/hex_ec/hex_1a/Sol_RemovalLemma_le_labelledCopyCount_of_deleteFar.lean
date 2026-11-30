-- Prove2me | solution 1 for RemovalLemma.le_labelledCopyCount_of_deleteFar
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:03:39.330268+00:00
-- url     : https://prove2.me/submissions/e8d71f96-92c3-436d-a846-a81e0290693b

module
public import Mathlib
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Definitions.hex_e1.hex_c0.Def_GraphRemovalLemma_Solution
public import Theorems.hex_4e.hex_ea.Thm_GraphRemoval_le_labelledCopyCount_of_deleteFar


set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open RemovalLemma
namespace RemovalLemma
theorem _root_.solution {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], G.DeleteFar (fun G' ↦ H.Free G') (ε * (card α ^ 2 : ℕ)) →
        δ * card α ^ card β ≤ G.labelledCopyCount H :=
  GraphRemoval.le_labelledCopyCount_of_deleteFar H hε
end RemovalLemma
