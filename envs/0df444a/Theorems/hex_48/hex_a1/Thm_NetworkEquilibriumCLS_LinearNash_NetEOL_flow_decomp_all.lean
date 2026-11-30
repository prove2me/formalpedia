-- Prove2me | Theorems.hex_48.hex_a1.Thm_NetworkEquilibriumCLS_LinearNash_NetEOL_flow_decomp_all
-- name    : NetworkEquilibriumCLS.LinearNash.NetEOL.flow_decomp_all
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:43.916118+00:00
-- url     : https://prove2.me/theorems/48a14e5a-a035-5d80-ac6e-b65e15c67787
-- title:
--   Polynomial-time decomposition of the integral flows of all players into simple paths
-- statement:
--   There is a polynomial-time algorithm with the following property. Let $G$ be a valid network with $n$ players. For every player $i$ let $k_i:E\to\mathbb N$ be an integral flow of value $D_i$ from $s_i$ to $t_i$:
--   $$\sum_e A_{v,e}k_{ie}=D_i\,b_{i,v}\qquad\text{for every vertex }v.$$
--   On input the encodings of $G$, of all $k_i$ and of all $D_i$, the algorithm outputs, for every player $i$, a list of pairs (edge list, weight) such that:
--
--   1. every edge list is a simple $s_i$–$t_i$ path;
--   2. the weights sum to $D_i$;
--   3. for every edge $e$, the total weight of the paths through $e$ is at most $k_{ie}$.
--
--   This is the classical flow decomposition, applied to every player. Repeatedly take a simple $s_i$–$t_i$ path in the support of the remaining flow (one exists while the remaining value is positive, by a cut argument), and subtract the minimum flow along it. Each step empties an edge, so at most $|E|$ paths are produced per player; the remainder is a circulation.
-- source:
--   Classical flow decomposition (Ford–Fulkerson 1962; Ahuja–Magnanti–Orlin, Network Flows, Thm 3.5), used for the PPAD membership of linear network congestion games cited in §5 of the mission paper

import Mathlib
import Definitions.hex_a0.hex_b7.Def_NetworkEquilibriumCLS_LinearNash_NetEOL

namespace NetworkEquilibriumCLS.LinearNash.NetEOL

theorem flow_decomp_all : ∃ dec : List Bool → List Bool, PolyTime dec ∧
    ∀ (G : Network), NetworkValid G →
    ∀ (k : Fin G.players → Fin G.edges → ℕ) (D : Fin G.players → ℕ),
      (∀ i v, ∑ e, inc G v e * (k i e : ℚ) = D i * dem G i v) →
      ∃ L : Fin G.players → List (List ℕ × ℕ),
        dec (encNetwork G ++ encList (encList encNat) (List.ofFn fun i => List.ofFn (k i)) ++
              encList encNat (List.ofFn D)) =
          encList (encList (fun en => encList encNat en.1 ++ encNat en.2)) (List.ofFn L) ∧
        ∀ i, (∀ en ∈ L i, PathListValid G i en.1) ∧ ((L i).map Prod.snd).sum = D i ∧
          ∀ e : Fin G.edges,
            (((L i).filter (fun en => decide (e.val ∈ en.1))).map Prod.snd).sum ≤ k i e := by sorry

end NetworkEquilibriumCLS.LinearNash.NetEOL
