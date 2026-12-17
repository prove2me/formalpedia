-- Prove2me | Theorems.hex_16.hex_5c.Thm_ParSparseBlossom_proposition_S2
-- name    : ParSparseBlossom.proposition_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:43.795129+00:00
-- url     : https://prove2.me/theorems/165c1fd3-d7df-5a66-b994-bbd9981240b8
-- title:
--   Proposition S2 — the edge distance $d_E$ is a metric on $E$
-- statement:
--   Let $G=(V,E)$ be a graph with positive edge weights $w(e)>0$. The edge distance of Definition S1,
--   $$d_E(e,e')=\min_{v\in e,\,v'\in e'}d_V(v,v')+\frac{w(e)+w(e')}2(1-\delta_{e,e'}),$$
--   is a metric on $E$: $d_E(e,e')=0$ if and only if $e=e'$; $d_E(e,e')=d_E(e',e)$; and $d_E(e,e'')\le d_E(e,e')+d_E(e',e'')$.
--
--   Differences from the source:
--   - encoding: a metric on E (real values) → an extended metric with values in [0, ∞] (d_E = ∞ between edges in different components); reason: on a connected graph, the detector graph of the paper, every value is finite and the statement is the source's; on a disconnected graph the source's minimum is +∞ as well
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Proposition S2, p. 19

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Proposition S2 (arXiv:2609.12262v1, p. 19), metric property of the edge distance: for a
weighted graph with positive weights, the edge distance `d_E` of Definition S1 is an (extended)
metric on `E`: `d_E(e, e') = 0` iff `e = e'`, it is symmetric, and it satisfies the triangle
inequality. Values lie in `[0, ∞]` (`∞` between edges in different components). -/
theorem proposition_S2 {V : Type*} (W : WGraph V) (hpos : W.PosWeights) :
    (∀ e e' : W.G.edgeSet, W.edist e e' = 0 ↔ e = e') ∧
    (∀ e e' : W.G.edgeSet, W.edist e e' = W.edist e' e) ∧
    (∀ e e' e'' : W.G.edgeSet, W.edist e e'' ≤ W.edist e e' + W.edist e' e'') := by sorry

end ParSparseBlossom
