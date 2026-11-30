-- Prove2me | Theorems.hex_1c.hex_78.Thm_ChenCapacityTerminals_Exact_Cond_added_root_arcs_raise_optimum
-- name    : ChenCapacityTerminals.Exact.Cond.added_root_arcs_raise_optimum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:16:59.688302+00:00
-- url     : https://prove2.me/theorems/1c78953f-54a0-5682-a83b-444336b02120
-- title:
--   Adding root arcs to enforce conditioning raises every rooted cut and the optimum
-- statement:
--   This formalizes the caution in the overview of the source (Section 1, "When can terminal queries share work?"): "The critical point is that conditioning now holds on the actual remaining cut function. Adding arcs solely to enforce conditioning could increase the optimum." It also covers the root arcs that Quanrud's approximation algorithm introduces to ensure the cut-versus-volume inequality ("The full approximation algorithm introduces root arcs to ensure that inequality [Qua26]").
--
--   Let $G$ be a directed network on $V$ and let $r$ be a root.
--   1. Appending a list of arcs $E'$ adds its cut values: for every $X$,
--   $$
--   f_{G+E'}(X)=f_G(X)+f_{E'}(X).
--   $$
--   2. If the appended arcs have nonnegative capacities, no cut decreases.
--   3. Let $r\in V$ and $\varepsilon>0$, and let $G'$ add a root arc $r\to v$ of capacity $\varepsilon$ for every $v\in V\setminus\{r\}$. Then every rooted sink side $X$ satisfies
--   $$
--   f_{G'}(X)\ge f_G(X)+\varepsilon .
--   $$
--   Consequently the rooted optimum strictly increases: $\lambda(G')\ge\lambda(G)+\varepsilon>\lambda(G)$.
--
--   So conditioning enforced by extra root arcs changes the cut function, and a minimum cut of the modified network need not certify the original optimum.
--
--   **Formalization Note.** Rooted sides and optima are `RootSide` and `OptimalRoot`, and the arcs appended in item 3 are listed by `(G.vertices.erase r).toList`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1, 'When can terminal queries share work?': 'Adding arcs solely to enforce conditioning could increase the optimum'; and 'The full approximation algorithm introduces root arcs to ensure that inequality [Qua26].'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cond

theorem added_root_arcs_raise_optimum (G : Network) (r : ℕ) (extra : List Arc) (ε : ℝ) (hε : 0 < ε) :
    -- appending arcs adds their cut values ...
    (∀ X : Finset ℕ, cut ⟨G.vertices, G.arcs ++ extra⟩ X = cut G X + cut ⟨G.vertices, extra⟩ X) ∧
    -- ... so arcs of nonnegative capacity never decrease a cut ...
    ((∀ e ∈ extra, 0 ≤ e.capacity) → ∀ X : Finset ℕ, cut G X ≤ cut ⟨G.vertices, G.arcs ++ extra⟩ X) ∧
    -- ... and root arcs r → v of capacity ε into every nonroot raise every rooted cut by at least ε,
    -- so they strictly increase the rooted optimum
    (r ∈ G.vertices →
      let G' : Network := ⟨G.vertices, G.arcs ++ (G.vertices.erase r).toList.map fun v => ⟨r, v, ε⟩⟩
      (∀ X, RootSide G r X → cut G X + ε ≤ cut G' X) ∧
      ∀ S S', OptimalRoot G r S → OptimalRoot G' r S' → cut G S + ε ≤ cut G' S') := by sorry

end ChenCapacityTerminals.Exact.Cond
