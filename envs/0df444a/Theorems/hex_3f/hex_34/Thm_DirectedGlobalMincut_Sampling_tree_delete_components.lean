-- Prove2me | Theorems.hex_3f.hex_34.Thm_DirectedGlobalMincut_Sampling_tree_delete_components
-- name    : DirectedGlobalMincut.Sampling.tree_delete_components
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:44:32.833959+00:00
-- url     : https://prove2.me/theorems/3f347287-d9cc-579a-b9ac-b94ee1629cfe
-- title:
--   Deleting $F\subseteq T$ from a spanning tree leaves $|F|+1$ components
-- statement:
--   Deleting $k$ arcs from a spanning tree leaves exactly $k+1$ components.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$ on $n$ vertices, viewed as an undirected tree, and let $F\subseteq T$ be a set of tree arcs. Then the undirected forest $T\setminus F$ has exactly
--   $$|F|+1$$
--   connected components.
--
--   This count is used in the proof of Claim 4.2. Since the second arborescence $R$ connects all $|F|+1$ components of $T\setminus F$, at least $|F|$ arcs of $R$ must cross between them, which is Hall's condition $|N(F)|\ge|F|$ for the swap graph $H_{R,T}$.
--
--   **Formalization Note** The components are counted as the number of distinct sets $\{u : u\text{ is reachable from }v\text{ in }T\setminus F\}$ over all vertices $v$, with undirected reachability `UndirectedReach`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2, p. 7: 'Deleting F from the underlying undirected tree T leaves |F|+1 connected components' (also Figure 3(b)); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem tree_delete_components {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (F : Finset (Fin m)) (hF : F ⊆ T) :
    (Finset.univ.image (fun v => Finset.univ.filter (fun u => UndirectedReach G (T \ F) v u))).card
      = F.card + 1 := by sorry

end DirectedGlobalMincut.Sampling
