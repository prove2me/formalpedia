-- Prove2me | Theorems.hex_2d.hex_ce.Thm_DirectedGlobalMincut_Sampling_hall_condition_tight
-- name    : DirectedGlobalMincut.Sampling.hall_condition_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:50.464273+00:00
-- url     : https://prove2.me/theorems/2dce1a9c-68aa-5937-8ee2-5b9578f6659a
-- title:
--   $P_T(f)=\{f\}$ for tree arcs, so $N_T(F)=F$ and Hall's condition is tight
-- statement:
--   The fundamental path of a tree arc is the arc itself, so Hall's condition for swaps is tight.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$. For an arc $e$, let $P_T(e)$ be the set of tree arcs on the undirected path in $T$ between the endpoints of $e$.
--
--   1. For every tree arc $f\in T$,
--   $$P_T(f)=\{f\} .$$
--   2. Consequently, taking $R=T$ in the swap graph $H_{R,T}$, the neighbourhood of any $F\subseteq T$ is $F$ itself:
--   $$N_T(F)=\{\,e\in T:\ P_T(e)\cap F\ne\emptyset\,\}=F .$$
--
--   So the inequality $|N_R(F)|\ge|F|$ verified in the proof of Claim 4.2 holds with equality for every $F$ when $R=T$. The perfect matching in $H_{T,T}$ is the identity, and the corresponding flow $g_T$ in $H_T$ routes $s_v\to y_f\to t_f$ for the tree arc $f$ entering $v$, recovering $T$ itself.
--
--   **Formalization Note** $P_T(e)$ is `pathEdges G T e`, the set of tree arcs whose single deletion disconnects the endpoints of $e$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.1 (definition of P_T(e) as the rest of the fundamental cycle) and Section 4.3, Hall's condition |N(F)| >= |F| in the proof of Claim 4.2; tightness for R = T; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem hall_condition_tight {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (F : Finset (Fin m)) (hF : F ⊆ T) :
    (∀ f ∈ T, pathEdges G T f = {f}) ∧
    T.filter (fun e => ∃ f ∈ F, f ∈ pathEdges G T e) = F := by sorry

end DirectedGlobalMincut.Sampling
