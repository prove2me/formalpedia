-- Prove2me | Theorems.hex_28.hex_d6.Thm_DirectedGlobalMincut_Sampling_path_meets_iff_separated
-- name    : DirectedGlobalMincut.Sampling.path_meets_iff_separated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:23:28.975964+00:00
-- url     : https://prove2.me/theorems/28d653d0-da66-5a3b-bfb2-11a4b6cd8d71
-- title:
--   $P_T(e)$ meets $F$ iff the endpoints of $e$ are separated in $T\setminus F$
-- statement:
--   The fundamental path of an arc meets a set of tree arcs exactly when deleting that set separates the arc's endpoints.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$, viewed as an undirected tree. For an arc $e=(u,v)$ of $G$, let $P_T(e)$ be the set of tree arcs on the unique undirected $u$–$v$ path in $T$. Then for every set $F$ of arcs,
--   $$P_T(e)\cap F\neq\emptyset\iff u\text{ and }v\text{ lie in different connected components of }T\setminus F .$$
--
--   This is the observation behind Hall's condition in the proof of Claim 4.2. The in-neighbourhood $N(F)$ of $F$ in the auxiliary bipartite graph $H_{R,T}$ consists exactly of the arcs of $R$ that cross between the components of $T\setminus F$. Since $R$ connects all components, $|N(F)|\ge|F|$. For $|F|=1$ this is the single-swap criterion: $(T\cup\{e\})\setminus\{f\}$ is spanning if and only if $f\in P_T(e)$.
--
--   **Formalization Note** $P_T(e)$ is `pathEdges G T e`, the set of tree arcs $f$ whose single deletion disconnects the endpoints of $e$. Connectivity in $T\setminus F$ is undirected reachability. $F$ is an arbitrary arc set; arcs outside $T$ play no role.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2 (Hall's condition), p. 7: 'The edges in N(F) are exactly the edges of R crossing these components, since P_T(e) meets F exactly when the endpoints of e lie in different components'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem path_meets_iff_separated {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (F : Finset (Fin m)) (e : Fin m) :
    (∃ f ∈ F, f ∈ pathEdges G T e) ↔ ¬ UndirectedReach G (T \ F) (G.tail e) (G.head e) := by sorry

end DirectedGlobalMincut.Sampling
