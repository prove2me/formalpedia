-- Prove2me | Theorems.hex_25.hex_3e.Thm_RemovalLemma_graph_removal
-- name    : RemovalLemma.graph_removal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T05:20:26.143689+00:00
-- url     : https://prove2.me/theorems/253e3181-3bbc-43c8-8cfd-a1b2670c6983
-- title:
--   Removal Lemma: graph removal
-- statement:
--   **Graph removal lemma** (Erdős–Frankl–Rödl 1986). For every finite graph `H` and every
--   `ε > 0` there is `δ > 0` such that every finite graph on `n` vertices with fewer than
--   `δ n ^ (card β)` labelled copies of `H` has an `H`-free subgraph obtained by deleting fewer than
--   `ε n²` edges.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/Solution.lean#L59-L64
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/Solution.lean#L59-L64

module
public import Mathlib
public import Definitions.hex_36.hex_a7.Def_RemovalLib_GraphRemoval
public import Definitions.hex_e1.hex_c0.Def_GraphRemovalLemma_Solution
public import Theorems.hex_76.hex_53.Thm_GraphRemoval_graph_removal

set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open RemovalLemma

theorem RemovalLemma.graph_removal {β : Type} [Fintype β] (H : SimpleGraph β) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α)
      [DecidableRel G.Adj], (G.labelledCopyCount H : ℝ) < δ * card α ^ card β →
        ∃ G' ≤ G, ∃ _ : DecidableRel G'.Adj,
          (#G.edgeFinset - #G'.edgeFinset : ℝ) < ε * (card α ^ 2 : ℕ) ∧ H.Free G' := by sorry
