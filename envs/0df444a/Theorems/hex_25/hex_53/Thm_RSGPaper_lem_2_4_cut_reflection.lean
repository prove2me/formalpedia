-- Prove2me | Theorems.hex_25.hex_53.Thm_RSGPaper_lem_2_4_cut_reflection
-- name    : RSGPaper.lem_2_4_cut_reflection
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:18:12.525887+00:00
-- url     : https://prove2.me/theorems/255305b5-eb33-521b-aa32-ce2393d16b36
-- title:
--   Reflection of cut vertices in a vertex involutive graph
-- statement:
--   Let a finite vertex involutive graph have a chosen family of valid local reflections. If a vertex $u$ is a cut vertex and $v$ is adjacent to $u$, the local reflection at $v$ sends $u$ to a cut vertex. A cut vertex separates two other vertices in its own component after deletion.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, Lemma 2.4, https://hexagonmath.org/2611.01261v2

import Definitions.hex_28.hex_b7.Def_rsg_paper_structure
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
set_option autoImplicit false
open RSGRecognition RSGPaper SimpleGraph

theorem RSGPaper.lem_2_4_cut_reflection {V : Type} [Finite V] (G : SimpleGraph V)
    (s : V → GraphAut G) (_valid : ∀ v, ValidAt G (.inl v) (s v))
    {u v : V} (_adjacent : G.Adj u v) :
    let cut := fun x : V =>
      ∃ a b : V, G.Reachable x a ∧ G.Reachable x b ∧ a ≠ x ∧ b ≠ x ∧
        ¬ ∃ p : G.Walk a b, x ∉ p.support
    cut u → cut ((s v).val u) := by sorry
