-- Prove2me | Theorems.hex_30.hex_34.Thm_CompactnessConjecture_exists_bipartite_min_degree_supported_subgraph
-- name    : CompactnessConjecture.exists_bipartite_min_degree_supported_subgraph
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:54:34.487131+00:00
-- url     : https://prove2.me/theorems/30340287-d780-4b36-80c1-0e324b2996e7
-- title:
--   CompactnessConjecture.exists_bipartite_min_degree_supported_subgraph
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | CompactnessAndDegeneracy | external Lean 4.33.1 validation; bundle SHA256 86bc545d4a19897e327d6a4e4f158eea1a7dff6ffc50a29b8e2a28c393e047b3

import Mathlib
import Definitions.hex_da.hex_d1.Def_CompactnessAndDegeneracy
set_option autoImplicit true
open CompactnessConjecture
noncomputable section
open Finset SimpleGraph
open scoped Classical

theorem CompactnessConjecture.exists_bipartite_min_degree_supported_subgraph
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hpositive : 0 < G.edgeFinset.card) :
    ∃ H : SimpleGraph V,
      H.IsBipartite ∧ H ≤ G ∧ 0 < Nat.card H.edgeSet ∧
      ∀ v : V, v ∈ H.support →
        G.edgeFinset.card ≤ 2 * Fintype.card V * H.degree v := by sorry
