-- Prove2me | Theorems.hex_1a.hex_a7.Thm_ChenCapacityTerminals_Exact_AppA_cluster_indegree_mass
-- name    : ChenCapacityTerminals.Exact.AppA.cluster_indegree_mass
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T02:43:17.082771+00:00
-- url     : https://prove2.me/theorems/1aa7e5f5-72f8-5393-b373-9a96b143b7ec
-- title:
--   Proposition A.1: a cluster has indegree mass $(c+2)b+c$, with indegrees $65$ and $129$
-- statement:
--   These are the indegree counts in the proof of Proposition A.1: "Its indegree-plus-one mass is $(c+2)b+c$, counting respectively $b$ vertex units, $b$ internal cycle incidences, $cb$ matching heads, and $c$ anchor heads … For the normalized weights of Section 4.1, the indegrees in a cluster are 65 and, at position zero, 129 … The total mass of $S$ is $k((c+2)b+c)$."
--
--   A target cluster $C_i$ has $b\ge1$ vertices at positions $p=0,\dots,b-1$. The vertex at position $p$ receives:
--   1. one arc of the internal directed cycle;
--   2. one matching arc for each of the $c$ offsets;
--   3. at position zero only, one arc from each of the $c$ anchors.
--
--   So its indegree is $\deg(p)=1+c+[p=0]\,c$. Then:
--   1. a cluster has indegree-plus-one mass $\sum_p(1+\deg(p))=(c+2)b+c$;
--   2. the $k$ clusters together, which form the optimum $S$, have mass $k((c+2)b+c)$;
--   3. for $c=64$ the indegrees are $65$, and $129$ at position zero.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Appendix A, proof of Proposition A.1, paragraph after 'No choice of ties exposes the optimum' (cluster masses, indegrees 65 and 129, total mass of S).

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.AppA

open Finset in
theorem cluster_indegree_mass (k b c : ℕ) (hb : 1 ≤ b) :
    -- a cluster vertex at position p receives one cycle arc, one matching arc per offset (c of them),
    -- and, at position zero only, one arc from each of the c anchors
    let deg : ℕ → ℕ := fun p => 1 + c + if p = 0 then c else 0
    -- its indegree-plus-one mass is (c + 2) b + c ...
    ((range b).sum fun p => 1 + deg p) = (c + 2) * b + c ∧
    -- ... the whole target side S has mass k ((c + 2) b + c) ...
    ((range k).sum fun _ => (range b).sum fun p => 1 + deg p) = k * ((c + 2) * b + c) ∧
    -- ... and with c = 64 the indegrees are 65, and 129 at position zero
    (c = 64 → (∀ p, p ≠ 0 → deg p = 65) ∧ deg 0 = 129) := by sorry

end ChenCapacityTerminals.Exact.AppA
