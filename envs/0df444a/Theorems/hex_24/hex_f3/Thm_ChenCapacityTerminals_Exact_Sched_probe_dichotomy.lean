-- Prove2me | Theorems.hex_24.hex_f3.Thm_ChenCapacityTerminals_Exact_Sched_probe_dichotomy
-- name    : ChenCapacityTerminals.Exact.Sched.probe_dichotomy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:30.140146+00:00
-- url     : https://prove2.me/theorems/24f32bc8-a9e8-5873-a2a5-0064f8262374
-- title:
--   Probe dichotomy: the cheapest probe shore is a rooted optimum, or every optimum avoids all probes
-- statement:
--   This is the dichotomy that lets terminal queries share work, from the overview in Section 1 of the source ("When can terminal queries share work?"): "Once a full-graph probe has been made to each selected terminal, either it has already recovered a minimum cut or an optimal sink side is disjoint from all tested vertices. In the second case we can contract those vertices to the root. ... We need no test for which alternative holds. We keep the probe results and search also among the cuts that avoid those vertices." It is stated with a lawful exact oracle.
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, and let $P\subseteq V\setminus\{r\}$ be a nonempty set of probed terminals. For $p\in P$, let $X_p$ be the shore returned by $O$ on the full-graph query $(G,r,p)$. Then:
--   1. some $p\in P$ has the cheapest probe shore: $f(X_p)\le f(X_q)$ for all $q\in P$;
--   2. for every such $p$, $X_p$ is a minimum $r$-$p$ sink side, and one of the following holds:
--      - $X_p$ is already a rooted minimum sink side, $f(X_p)=\lambda$;
--      - every rooted minimum sink side $S$ is disjoint from $P$.
--
--   **Formalization Note.** Lawfulness is `LawfulExactOracle`, and optimality is `OptimalRoot` and `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, paragraph 'When can terminal queries share work?': 'either it has already recovered a minimum cut or an optimal sink side is disjoint from all tested vertices ... We need no test for which alternative holds.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem probe_dichotomy (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices)
    (P : Finset ℕ) (hP : P ⊆ G.vertices.erase r) (hPne : P.Nonempty) :
    -- a cheapest shore among the probes r-to-p, p ∈ P, exists ...
    (∃ p ∈ P, ∀ q ∈ P, cut G (O ⟨G, r, p⟩).shore ≤ cut G (O ⟨G, r, q⟩).shore) ∧
    -- ... and every cheapest probe shore either is already a rooted optimum,
    -- or else every rooted optimum avoids all probed vertices
    ∀ p ∈ P, (∀ q ∈ P, cut G (O ⟨G, r, p⟩).shore ≤ cut G (O ⟨G, r, q⟩).shore) →
      OptimalPair G r p (O ⟨G, r, p⟩).shore ∧
      (OptimalRoot G r (O ⟨G, r, p⟩).shore ∨ ∀ S, OptimalRoot G r S → Disjoint S P) := by sorry

end ChenCapacityTerminals.Exact.Sched
