-- Prove2me | Theorems.hex_04.hex_4f.Thm_AgnosticTNS_Aux_ERM_remove_dimension_one_edges
-- name    : AgnosticTNS.Aux.ERM.remove_dimension_one_edges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:03:13.247804+00:00
-- url     : https://prove2.me/theorems/044fb3f2-1ef7-555a-b9dd-274cabf0bb81
-- title:
--   Edges of dimension one can be removed: $S_d(G,w)=S_d(G',w')$ (Definition 2.1)
-- statement:
--   This formalizes the remark after Definition 2.1 of Caro–McHugh–Strelchuk: "For fixed edge dimensions $w$, an edge of dimension one can be removed without changing $S_d(G,w)$". It is stated for removing any set of edges at once.
--
--   Let $G\subseteq G'$ be graphs on $[n]$ (every edge of $G$ is an edge of $G'$). Let $w$ be bond dimensions on the edges of $G$ and $w'$ bond dimensions on the edges of $G'$, such that
--
--   1. $w'(e)=w(e)$ for every edge $e$ of $G$, and
--   2. $w'(e)=1$ for every edge $e$ of $G'$ that is not an edge of $G$.
--
--   Then the two tensor network state classes coincide:
--   $$
--   S_d(G,w)=S_d(G',w').
--   $$
--
--   Consequently, bond dimensions equal to one can always be dropped from, or added to, the network graph. Graph parameters are evaluated on the given graph, but the class for fixed $w$ only depends on the edges of dimension at least two.
--
--   **Formalization Note** $S_d(G,w)$ is the platform definition `AgnosticTNS.TNS`; $G\subseteq G'$ is `G ≤ G'`.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), paragraph after Definition 2.1 ('For fixed edge dimensions w, an edge of dimension one can be removed without changing S_d(G, w)'), p.12

import Mathlib
import Definitions.hex_02.hex_c6.Def_AgnosticTNS_TNS
open AgnosticTNS

namespace AgnosticTNS.Aux.ERM

theorem remove_dimension_one_edges {n : ℕ} (d : ℕ) (G G' : SimpleGraph (Fin n)) (hGG : G ≤ G')
    (w : G.edgeSet → ℕ) (w' : G'.edgeSet → ℕ)
    (hw : ∀ (e : G'.edgeSet) (h : e.1 ∈ G.edgeSet), w' e = w ⟨e.1, h⟩)
    (h1 : ∀ e : G'.edgeSet, e.1 ∉ G.edgeSet → w' e = 1) :
    TNS d G w = TNS d G' w' := by sorry

end AgnosticTNS.Aux.ERM
