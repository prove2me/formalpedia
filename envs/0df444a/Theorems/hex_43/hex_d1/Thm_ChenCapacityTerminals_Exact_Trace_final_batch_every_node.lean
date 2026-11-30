-- Prove2me | Theorems.hex_43.hex_d1.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_every_node
-- name    : ChenCapacityTerminals.Exact.Trace.final_batch_every_node
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:51:01.970194+00:00
-- url     : https://prove2.me/theorems/43d12f7a-0e79-5820-a686-eb61cd3976cd
-- title:
--   Trace example, every recursion node: in each restriction to a union of pairs, regions are the pairs meeting $J$ and leaves report 17
-- statement:
--   This determines every node of the Theorem 3.2 recursion in the final batch of the Section 4.1 trace example of the source. The source says: "After $h$ is pinned, the optimal pairs retain their exact cost. ... The final batch tests the 256 remaining labels and returns 17." The recursion runs Lemma 3.1 in the current region's restriction ("recurse with that list on the restriction to $B_i$"), and "a singleton call runs a fixed-pair minimum cut in that graph".
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root. Let $z\ge2P+2$ be a fresh supersink. Let $D\subseteq C$ be any union of whole pairs, and let $R'$ be the restriction of $R$ to $D$ (arcs with head in $D$, external tails redirected to the root). Then:
--   1. for every group $J\subseteq D$, the Lemma 3.1 oracle call in $R'$ at $U=32$ returns the union of the pairs meeting $J$:
--   $$
--   B(J)=\{n\in C:\exists m\in J,\ \lfloor n/2\rfloor=\lfloor m/2\rfloor\} ;
--   $$
--   2. for every label $n\in D$, its pair $\{m\in C:\lfloor m/2\rfloor=\lfloor n/2\rfloor\}$ is a minimum $q$-to-$n$ sink side of $R'$, of value $17$.
--
--   Starting from the top region $D=C$, every region produced by the recursion is again a union of whole pairs, so item 1 applies at every depth. Every leaf reports the original optimum $17$.
--
--   **Formalization Note.** Both restrictions are written as in `ChenCapacityTerminals.Exact.redirect_restriction`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'After h is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17'; Lemma 3.1 and the Theorem 3.2 recursion (Section 3).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem final_batch_every_node (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
    (z : ℕ) (hz : 2 * P + 2 ≤ z) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i (so both labels of pair i have n / 2 = i + 1)
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- every recursion node of the final batch: a region D ⊆ C that is a union of whole pairs,
    -- and the restriction R' of the pinned graph to D
    ∀ D ⊆ C, (∀ n ∈ D, ∀ m ∈ C, m / 2 = n / 2 → m ∈ D) →
      let R' : Network := ⟨insert 0 D, (R.arcs.filter (fun a => a.head ∈ D)).map
        (fun a => ⟨if a.tail ∈ D then a.tail else 0, a.head, a.capacity⟩)⟩
      -- the Lemma 3.1 call in R' at U = 32 for any group J ⊆ D returns the pairs meeting J ...
      (∀ J ⊆ D, (O ⟨enclosureNetwork R' J 32 z, 0, z⟩).shore.erase z =
        C.filter fun n => ∃ m ∈ J, n / 2 = m / 2) ∧
      -- ... and every leaf {n} has its pair as a minimum q-to-n side of R', of value 17
      (∀ n ∈ D, OptimalPair R' 0 n (C.filter fun m => m / 2 = n / 2) ∧
        cut R' (C.filter fun m => m / 2 = n / 2) = 17) := by sorry

end ChenCapacityTerminals.Exact.Trace
