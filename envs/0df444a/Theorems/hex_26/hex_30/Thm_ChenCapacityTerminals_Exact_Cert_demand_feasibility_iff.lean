-- Prove2me | Theorems.hex_26.hex_30.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_iff
-- name    : ChenCapacityTerminals.Exact.Cert.demand_feasibility_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:24:54.576129+00:00
-- url     : https://prove2.me/theorems/2630a34d-290c-5b92-bf7f-b1fda9740f9b
-- title:
--   Supply–demand equivalence: $w(X)\le f(X)$ for all source-free $X$ iff the sources can deliver $w$
-- statement:
--   This is the equivalence invoked in the proof of Corollary 2.4: "Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set $X$ disjoint from the sources with $f(X)<Lb(X)/(C_dt)$." It is stated here for arbitrary nonnegative demands, as a supply–demand theorem of Gale type.
--
--   Let $G$ be a finite directed network with nonnegative capacities $c$ and at most one arc per ordered pair. Let $\mathrm{Src}$ be a set of sources and $w\ge0$ a demand at every vertex. Write $f(X)$ for the capacity of the arcs entering $X$. The following are equivalent.
--   1. **Cut condition.** For every set $X$ disjoint from the sources,
--   $$w(X)\le f(X) .$$
--   2. **Feasible delivery.** There is a flow $g$ with $0\le g\le c$ on the arcs whose net inflow at every vertex $v\notin\mathrm{Src}$ is exactly $w(v)$.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`. The net inflow is $-\mathrm{netFlowOut}$, and $f(X)$ is `arcSum G G.cap Xᶜ X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, proof of Corollary 2.4: 'Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set X disjoint from the sources with f(X) < Lb(X)/(C_d t)'.

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cert

theorem demand_feasibility_iff {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (w : N → ℝ) (hw : ∀ v, 0 ≤ w v) :
    -- every source-free set can be supplied through its entering arcs ...
    (∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff the sources can jointly deliver w to every other vertex
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ∉ Src → -netFlowOut G g v = w v := by sorry

end ChenCapacityTerminals.Exact.Cert
