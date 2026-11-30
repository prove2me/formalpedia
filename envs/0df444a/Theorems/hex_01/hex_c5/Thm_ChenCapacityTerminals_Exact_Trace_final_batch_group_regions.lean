-- Prove2me | Theorems.hex_01.hex_c5.Thm_ChenCapacityTerminals_Exact_Trace_final_batch_group_regions
-- name    : ChenCapacityTerminals.Exact.Trace.final_batch_group_regions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:06.034128+00:00
-- url     : https://prove2.me/theorems/01c5d2d1-7f42-54b0-8119-0358b39b2908
-- title:
--   Trace example, every final-batch group: the Lemma 3.1 region of a label group $J$ is the union of the pairs meeting $J$
-- statement:
--   This determines every Lemma 3.1 region in the final batch of the Section 4.1 trace example of the source. The source says: "After $h$ is pinned, the optimal pairs retain their exact cost. In this implementation the intermediate levels add no new terminal. The final batch tests the 256 remaining labels and returns 17." The batch is the recursion of Theorem 3.2. Each group $J$ of labels gets one fixed-pair flow (Lemma 3.1) at threshold $U=2L=32$, and the group is then split in half.
--
--   Let $O$ be a lawful exact oracle, and let $G$ be the trace network with $P$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root $q=0$. Let $z\ge2P+2$ be a fresh supersink. Then for every group $J\subseteq C$ of labels, the oracle region for $J$ at $U=32$ (with $z$ removed) is exactly the union of the pairs that meet $J$:
--   $$
--   B(J)=\bigcup_{i\,:\,\{a_i,b_i\}\cap J\neq\emptyset}\{a_i,b_i\}.
--   $$
--   In label arithmetic, both labels of pair $i$ satisfy $\lfloor n/2\rfloor=i+1$, so $B(J)=\{n\in C:\exists m\in J,\ \lfloor n/2\rfloor=\lfloor m/2\rfloor\}$.
--
--   Special cases:
--   - $J=C$ gives $B=C$, as in `ChenCapacityTerminals.Exact.Trace.final_batch_region`;
--   - a single label gives its pair, as in `ChenCapacityTerminals.Exact.Trace.final_batch_returns_17`;
--   - $J=\emptyset$ gives $B=\emptyset$.
--
--   So in this example every recursive call's region is a union of whole optimal pairs.
--
--   **Formalization Note.** The supersink network is `enclosureNetwork R J 32 z`. $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1, 'Tracing a missed optimum through the schedule' (p. 10): 'After h is pinned, the optimal pairs retain their exact cost ... The final batch tests the 256 remaining labels and returns 17'; Lemma 3.1 and the Theorem 3.2 recursion (Section 3).

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem final_batch_group_regions (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O) (P : ℕ)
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
    -- for every group J of remaining labels, the Lemma 3.1 oracle call at U = 2L = 32 returns
    -- exactly the union of the pairs that meet J
    ∀ J ⊆ C, (O ⟨enclosureNetwork R J 32 z, 0, z⟩).shore.erase z =
      C.filter fun n => ∃ m ∈ J, n / 2 = m / 2 := by sorry

end ChenCapacityTerminals.Exact.Trace
