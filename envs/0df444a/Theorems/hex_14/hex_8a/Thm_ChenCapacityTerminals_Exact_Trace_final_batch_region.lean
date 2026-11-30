-- Prove2me | Theorems.hex_14.hex_8a.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_region
-- name    : ChenCapacityTerminals.Exact.Trace.final_batch_region
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:55:39.122182+00:00
-- url     : https://prove2.me/theorems/148ad555-973e-45a8-b48d-9eb359156766
-- title:
--   Trace example, final batch: after pinning $h$, the Lemma 3.1 region for all $2P$ remaining labels at $U=32$ is everything
-- statement:
--   This is the final batch of the Section 4.1 trace example of the source: "After $h$ is pinned, the optimal pairs retain their exact cost. In this implementation the intermediate levels add no new terminal. The final batch tests the 256 remaining labels and returns 17." The batch's first step is Lemma 3.1: one fixed-pair flow from the root to a supersink fed by an arc of capacity $U$ from every label in the group.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$. Let $C=V\setminus\{r,h\}$ be the remaining labels, and let $R$ be $G$ with $\{r,h\}$ identified to the root. Let $z\ge2P+2$ be a fresh supersink. Then:
--   1. $|C|=2P$, which is 256 for $P=128$;
--   2. the single Lemma 3.1 oracle call for the group $J=C$ at threshold $U=2L=32$ returns the region $C$ itself, once $z$ is removed.
--
--   Indeed, for $X\subseteq C$, each pair contributes to the objective $f(X)-32|X|$:
--   - $-47$ if the whole pair lies in $X$;
--   - $+86$ if only $a_i$ does;
--   - $+69$ if only $b_i$ does;
--   - $0$ if neither does.
--
--   So the objective is uniquely minimized by $X=C$, with value $-47P$.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork R C 32 z`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`, and $R$ is written as in `ChenCapacityTerminals.Exact.redirect_restriction`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'After h is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17'; Lemma 3.1.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem final_batch_region (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- the final batch tests all 2P remaining labels at threshold U = 2L = 32: the single
    -- Lemma 3.1 oracle call returns the region consisting of every remaining label
    C.card = 2 * P ∧ (O ⟨enclosureNetwork R C 32 z, 0, z⟩).shore.erase z = C := by sorry

end ChenCapacityTerminals.Exact.Trace
