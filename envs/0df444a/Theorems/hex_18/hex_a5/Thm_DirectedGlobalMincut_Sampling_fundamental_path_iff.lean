-- Prove2me | Theorems.hex_18.hex_a5.Thm_DirectedGlobalMincut_Sampling_fundamental_path_iff
-- name    : DirectedGlobalMincut.Sampling.fundamental_path_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:00.890629+00:00
-- url     : https://prove2.me/theorems/18a598b1-c041-487a-8483-b636cdd8c9e6
-- title:
--   The fundamental path $P_T(e)$: tree arcs separating exactly one endpoint of $e$ from the root
-- statement:
--   Ancestor characterization of fundamental paths.
--
--   Let $T$ be a spanning $r$-arborescence of $G$, and let $e=(u,v)$ be any arc. The fundamental path $P_T(e)$ is the set of tree arcs whose removal disconnects $u$ from $v$ in the underlying undirected tree, i.e. the arcs of the unique undirected $u$–$v$ path in $T$. A tree arc $f$ lies on $P_T(e)$ if and only if the subtree below $\mathrm{head}(f)$ contains exactly one of the endpoints of $e$:
--
--   $$f\in P_T(e)\iff f\in T\ \text{ and }\ \bigl[u\in T_{\mathrm{head}(f)}\bigr]\ne\bigl[v\in T_{\mathrm{head}(f)}\bigr],$$
--
--   where $T_x$ denotes the set of descendants of $x$ (including $x$).
--
--   Equivalently, $P_T(e)$ is the symmetric difference of the root paths of $u$ and $v$. This is the form used to decompose $P_T(e)$ into heavy-chain intervals and light arcs in Section 4.4.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1, p. 5 ('For each edge e = (u, v) in E, let P_T(e) be the set of tree edges on the unique undirected u-v path in T'); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
namespace DirectedGlobalMincut.Sampling

theorem fundamental_path_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (e f : Fin m) :
    f ∈ pathEdges G T e ↔ f ∈ T ∧
      ¬ (Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) (G.head f) (G.tail e) ↔
        Relation.ReflTransGen (fun x y => ∃ a ∈ T, G.tail a = x ∧ G.head a = y) (G.head f) (G.head e)) := by sorry

end DirectedGlobalMincut.Sampling
