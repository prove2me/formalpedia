-- Prove2me | Theorems.hex_1a.hex_21.Thm_ChenCapacityTerminals_Exact_Guide_mixed_node_bundle
-- name    : ChenCapacityTerminals.Exact.Guide.mixed_node_bundle
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:25:31.259761+00:00
-- url     : https://prove2.me/theorems/1a21cda5-b8d9-5eb0-b347-c948c73c60aa
-- title:
--   Lemma 2.3: a strongly connected mixed node has a single-tail bundle $>\tau$ entering $X$
-- statement:
--   This is the "mixed targets" step in the proof of Lemma 2.3: every mixed part contains more than $\tau$ of original capacity that enters the sink side $X$ and has both endpoints inside the part.
--
--   Consider an inclusion-minimal mixed merge node. Its children $\mathcal S$ are vertex sets, each of which is monochromatic: wholly inside $X$ or disjoint from $X$. Some child is inside and some nonempty child is outside. The quotient digraph on the children, with an edge $A\to C$ when one original vertex $u\in A$ sends weight $w(u,C)>\tau$ into $C$, is strongly connected, because the node was formed as an SCC. Then there are an outside child $A$, an inside child $B\subseteq X$, and an original tail $u\in A$ with $u\notin X$ and
--   $$w(u,B)>\tau .$$
--   These arcs from $u$ into $B$ form a bundle of weight greater than $\tau$. It enters $X$ and both its endpoints lie in the node.
--
--   In the paper: "Every mixed part $C$ contains more than $\tau$ of original entering capacity with both endpoints in $C$. Indeed, descend to an inclusion-minimal mixed node within $C$. Its children are monochromatic. Strong connectivity on its children gives an edge from an outside child to an inside child, with a single original tail supplying the required bundle."
--
--   **Formalization Note.** Strong connectivity is stated with `Relation.ReflTransGen` of the quotient-edge relation restricted to the children.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2.3, proof of Lemma 2.3, paragraph 'Mixed targets': 'descend to an inclusion-minimal mixed node within C. Its children are monochromatic. Strong connectivity on its children gives an edge from an outside child to an inside child, with a single original tail supplying the required bundle.'

import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Guide

theorem mixed_node_bundle {V : Type} (S : Set (Finset V)) (X : Finset V) (w : V → Finset V → ℝ) (τ : ℝ)
    -- the quotient digraph on the children of a merge node is strongly connected, where
    -- A → C means one original vertex u ∈ A sends more than τ into C
    (hscc : ∀ A ∈ S, ∀ B ∈ S, Relation.ReflTransGen
      (fun A C => A ∈ S ∧ C ∈ S ∧ ∃ u ∈ A, τ < w u C) A B)
    -- the children are monochromatic: wholly inside X or disjoint from X
    (hmono : ∀ A ∈ S, A ⊆ X ∨ Disjoint A X)
    -- the node is mixed: it has a nonempty inside child and a nonempty outside child
    (hin : ∃ B ∈ S, B ⊆ X) (hout : ∃ A ∈ S, A.Nonempty ∧ Disjoint A X) :
    -- then a single original tail u outside X, in an outside child, sends more than τ
    -- into an inside child: a bundle of weight > τ internal to the node that enters X
    ∃ A ∈ S, ∃ B ∈ S, B ⊆ X ∧ ∃ u ∈ A, u ∉ X ∧ τ < w u B := by sorry

end ChenCapacityTerminals.Exact.Guide
