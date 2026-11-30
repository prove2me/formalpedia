-- Prove2me | Theorems.hex_40.hex_be.Thm_ChenCapacityTerminals_Exact_Trace_pinned_conditioning_rate
-- name    : ChenCapacityTerminals.Exact.Trace.pinned_conditioning_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:57:06.688136+00:00
-- url     : https://prove2.me/theorems/40bec0b6-e7bd-5f48-97ac-435ee53900b9
-- title:
--   Trace example: the pinned graph is conditioned at the exact rate $17/5$ for indegree masses ($17/2$ for unit masses)
-- statement:
--   This computes the exact conditioning rate (3) of the pinned graph in the Section 4.1 trace example of the source. Section 3 defines conditioning: "Attach an integer $b(v)\ge1+\deg^-_D(v)$ to each nonroot ... We say $D$ is conditioned at rate $\eta$ for this mass if $f_D(X)\ge\eta\,b(X)$." Section 4 uses "the integer mass $b(v)=1+\deg^-(v)$, measured in this original orientation", and Corollary 4.1 says that pinning yields "a graph conditioned for the surviving original masses". In the trace example, "After $h$ is pinned, the optimal pairs retain their exact cost."
--
--   Let $G$ be the trace network with $P\ge1$ pairs: $r=0$, $h=1$, $a_i=2+2i$, $b_i=3+2i$, with
--   - $r\to h$ of capacity 87;
--   - $r\to a_i$ of capacity 17;
--   - $a_i\rightleftarrows b_i$ of capacity 101;
--   - a unit arc from each pair vertex to $h$.
--
--   Pin $h$: let $C=V\setminus\{r,h\}$, and let $R$ be $G$ with $\{r,h\}$ identified to the root. In the positive support, $a_i$ has incoming arcs from $r$ and $b_i$, and $b_i$ only from $a_i$. So the indegree-plus-one masses are $b(a_i)=3$ and $b(b_i)=2$ (even labels $3$, odd labels $2$). Then:
--   1. $R$ is conditioned at rate $17/5$ for these masses:
--   $$
--   f_R(X)\ \ge\ \tfrac{17}{5}\,b(X)\qquad(X\subseteq C) ;
--   $$
--   2. $R$ is conditioned at rate $17/2$ for unit masses: $f_R(X)\ge\tfrac{17}{2}|X|$;
--   3. neither rate can be raised. A whole pair has cut $17$, mass $5$ and cardinality $2$, so both inequalities are tight there.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned R 0 b η`. The mass is written `fun n => if n % 2 = 0 then 3 else 2`, and $G$ is the complete arc-record network of `Trace.cap`, as in `ChenCapacityTerminals.Exact.Trace.missed_optimum_network`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, conditioning (3) (p. 6); Section 4 masses b(v) = 1 + deg^-(v) and Corollary 4.1 (p. 9); trace example of Section 4.1 (p. 10: 'After h is pinned, the optimal pairs retain their exact cost').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications
import Definitions.hex_16.hex_3f.Def_CCT_TraceExample

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Trace

theorem pinned_conditioning_rate (P : ℕ) (hP : 0 < P) :
    -- vertex labels: r = 0, h = 1, a_i = 2 + 2i, b_i = 3 + 2i
    let e : Trace.TV P → ℕ := fun v => Sum.elim (fun x : Bool => if x then 1 else 0)
      (fun p : Fin P × Bool => 2 + 2 * (p.1 : ℕ) + if p.2 then 0 else 1) v
    let G : Network := ⟨univ.image e, (univ : Finset (Trace.TV P)).toList.flatMap fun u =>
      (univ : Finset (Trace.TV P)).toList.map fun v => (⟨e u, e v, (Trace.cap u v : ℝ)⟩ : Arc)⟩
    -- pin h: identify {r, h} to the root; C is the set of remaining labels
    let C : Finset ℕ := G.vertices \ {0, 1}
    let R : Network := ⟨insert 0 C, (G.arcs.filter (fun a => a.head ∈ C)).map
        (fun a => ⟨if a.tail ∈ C then a.tail else 0, a.head, a.capacity⟩)⟩
    -- indegree-plus-one masses of the positive support: a_i has in-arcs from r and b_i, b_i from a_i
    let bm : ℕ → ℕ := fun n => if n % 2 = 0 then 3 else 2
    -- the pinned graph is conditioned at rate 17/5 for these masses, and at rate 17/2 for unit masses ...
    Conditioned R 0 bm (17 / 5) ∧ Conditioned R 0 (fun _ => 1) (17 / 2) ∧
    -- ... and neither rate can be raised: a whole pair has mass 5 (cardinality 2) and cut 17
    (∀ η : ℝ, 17 / 5 < η → ¬ Conditioned R 0 bm η) ∧
    (∀ η : ℝ, 17 / 2 < η → ¬ Conditioned R 0 (fun _ => 1) η) := by sorry

end ChenCapacityTerminals.Exact.Trace
