-- Prove2me | Theorems.hex_0b.hex_95.Thm_NetworkEquilibriumCLS_LinearNash_Diss_comparing_node
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.comparing_node
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:47:55.794056+00:00
-- url     : https://prove2.me/theorems/0b95a3d3-b5fe-4cb8-b545-5b3ea67027d8
-- title:
--   A comparing node takes the colour opposite to its decisive pair
-- statement:
--   Let $w$ be a nonnegative weighted graph on vertex set $V$ and let $b:V\to\{0,1\}$ be a local maximum of the cut under single-vertex flips. Write $w_{vr}$ for the symmetric weight of the edge $\{v,r\}$.
--
--   Fix a vertex $v$, a list of disjoint pairs $(u^1_1,u^2_1),\dots,(u^1_k,u^2_k)$ and two further vertices $p,q$, all distinct. Assume:
--
--   1. every pair is **balanced and split**: $w_{v u^1_i}=w_{v u^2_i}$ and $b(u^1_i)\ne b(u^2_i)$;
--   2. $p$ and $q$ have the same colour $c$;
--   3. all remaining vertices together are lighter than the pair $(p,q)$:
--   $$\sum_{r\notin\{p,q,u^j_i\}} w_{vr}\;<\;w_{vp}+w_{vq}.$$
--
--   Then $b(v)=\neg c$.
--
--   In the dissertation's language, $v$ is a comparing node (Definition 4.3.2, pp.94–95). The split pairs above the decisive weight cancel, and the decisive pair $(p,q)$ is the heaviest pair whose two members share a colour. The lemma says that in a local optimum of the undegraded graph, $v$ takes the colour opposite to its decisive neighbours. This is the conclusion that the Substituting Lemma 4.3.3 (p.96) provides for guided comparing nodes after degradation. It is used for the nodes $d^\kappa$, $g^\kappa_i$ and $x^\kappa_i$ throughout the proof of Theorem 4.4.2 (Tables 4.2 and 4.3, pp.108–109) when the degree-5 substitution is skipped.
--
--   **Formalization Note** The pairs are a list `L` of vertex pairs. Distinctness is the `Nodup` hypothesis on `p :: q :: (firsts ++ seconds)`, and the remaining vertices are the complement of that list's `toFinset`.
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), Definition 4.3.2 (comparing node, pp.94–95) and the Substituting Lemma 4.3.3 (p.96), as used in the proof of Theorem 4.4.2 (Tables 4.2, 4.3, pp.108–109)

import Definitions.hex_7f.hex_20.Def_NetworkEquilibriumCLS_LinearNash_CutBias
open Finset

theorem NetworkEquilibriumCLS.LinearNash.Diss.comparing_node {n : ℕ} (w : Fin n → Fin n → ℕ) (b : Fin n → Bool)
    (hb : NetworkEquilibriumCLS.LinearNash.LocalMaxCut w b) (v : Fin n)
    (L : List (Fin n × Fin n)) (p q : Fin n) (c : Bool)
    (hnd : (p :: q :: (L.map Prod.fst ++ L.map Prod.snd)).Nodup)
    (hpair : ∀ e ∈ L, NetworkEquilibriumCLS.LinearNash.symW w v e.1 = NetworkEquilibriumCLS.LinearNash.symW w v e.2 ∧ b e.1 ≠ b e.2)
    (hp : b p = c) (hq : b q = c)
    (hrest : ∑ r ∈ (p :: q :: (L.map Prod.fst ++ L.map Prod.snd)).toFinsetᶜ, NetworkEquilibriumCLS.LinearNash.symW w v r <
      NetworkEquilibriumCLS.LinearNash.symW w v p + NetworkEquilibriumCLS.LinearNash.symW w v q) :
    b v = !c := by sorry
