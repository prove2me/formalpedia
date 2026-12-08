-- Prove2me | Theorems.hex_09.hex_f9.Thm_ParSparseBlossom_lemma_S19
-- name    : ParSparseBlossom.lemma_S19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:48.849751+00:00
-- url     : https://prove2.me/theorems/09f9fda1-6eb9-5ef8-8a44-cc163ea4636a
-- title:
--   Lemma S19 — an invalid SB cluster contains a persistent root, outer throughout $[0,t]$
-- statement:
--   Run sparse blossom on a finite graph with even positive integer weights, from one singleton tree per detection event $v\in D$ ($D$ disjoint from the boundary), with any tie-breaking rule. Let the SB cluster $S_t$ of an active detector be invalid at time $t$ (the run has a state at time $t$). Then there is an active detector $v\in S_t$ such that the alternating tree containing $v$ at time $t$ lies in $S_t$ and, at every time $t'\in[0,t]$, the top-level active region containing $v$ is the root of an alternating tree, in particular an outer node with growth rate $+1$.
--
--   Differences from the source:
--   - reading: sparse blossom of Ref. [20], described informally in Sec. S1 (graph-fill regions, events (a)-(g), δ = 1) → the event-driven blossom dynamics of ParSparseBlossom.SparseBlossom: regions collide when d_V(u, v) ≤ cover(u) + cover(v), boundary hits when d_V(u, V_bd) ≤ cover(u), events (a)-(g) processed one at a time at each integer time, then outer radii +1 and inner radii −1, stop when no alternating tree remains; reason: the paper prints no formal model; this is the primal-dual model of Sec. S1 with uniform dual update δ = 1 and regions represented by their radii
--   - reading: simultaneous events are processed by the implementation in an unspecified order → every tie-breaking rule given by an injective ranking ρ of event keys (a detector pair, a detector and the boundary, an imploding node); at each time the enabled event of least rank is processed; reason: the source does not fix the order; the statement is required for every rule that depends only on the objects an event involves; rules that depend on the global history of a priority queue are not covered
--   - reading: edge weights scaled to even integers so that all sparse-blossom events occur at integer times (p. 4, Sec. S1), a standing convention not repeated in the statement → hypothesis EvenWeights (every weight is 2m, m ≥ 1 a natural number); reason: the standing convention of the paper for every sparse-blossom statement (Definition S17 relies on it)
--   - reading: SB clusters (Definition S18): singletons merged on a COLLIDE event between regions of different SB clusters with one region growing; highlighted mono-edges → SB clusters as classes of detectors joined by processed collision events, with the vertices and mono-edges explored by their regions up to time t; reason: pins the merge rule and the explored region in the dynamics model; a collision event always involves a growing (outer) region
--   - reading: "tracing the ancestry of T_t backward in time, the root associated with v is preserved" → at every integer time t' ≤ t, the top-level node containing v has status outer with no parent (a tree root); reason: the ancestry is read off the states at integer times; the root node may become a blossom containing v, which is still a root
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S19, p. 27

import Mathlib
import Definitions.hex_26.hex_fd.Def_ParSparseBlossom_SparseBlossom

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S19 (arXiv:2609.12262v1, p. 27), persistent root for an invalid SB cluster: in the
sparse-blossom run on a detection-event set `D` (finite graph, even positive integer weights, any
tie-breaking rule), let the SB cluster of the active detector `u` be invalid at time `t`. Then it
contains an active detector `v` whose alternating tree at time `t` lies in the SB cluster and such
that, at every time `t' ∈ [0, t]`, the top-level active region containing `v` is the root of an
alternating tree (an outer node, growth rate `+1`). -/
theorem lemma_S19 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (hev : W.EvenWeights) (D : Set V) (hD : D ∩ W.bd = ∅) (ρ : EvKey V → ℕ) (hρ : IsTieRule ρ)
    (t : ℕ) (u : V) (hu : u ∈ D) (hst : ∃ s, W.stateAt ρ (fresh D) t = some s)
    (hinv : ¬ W.SBValid ρ (fresh D) t u) :
    ∃ v, W.SameSB ρ (fresh D) t u v ∧ W.TreeInSB ρ (fresh D) t u v ∧
      ∀ t' ≤ t, ∃ s T, W.stateAt ρ (fresh D) t' = some s ∧ topOf s v = some T ∧
        T.st = Status.outer none := by sorry

end ParSparseBlossom
