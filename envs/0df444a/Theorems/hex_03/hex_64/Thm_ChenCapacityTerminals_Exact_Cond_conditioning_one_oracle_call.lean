-- Prove2me | Theorems.hex_03.hex_64.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_one_oracle_call
-- name    : ChenCapacityTerminals.Exact.Cond.conditioning_one_oracle_call
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:39:53.869547+00:00
-- url     : https://prove2.me/theorems/03646972-ede8-539a-b11d-55373fda5f99
-- title:
--   Corollary 4.1 test: one oracle call to a supersink decides conditioning at rate $\eta$
-- statement:
--   This is the conditioning test after Corollary 4.1 of the source, with the single flow computed by a lawful exact oracle: "The property in Corollary 4.1 can be tested without knowing $\lambda$. Attach a supersink and add an arc of capacity $\eta_d b(v)$ from each nonroot $v$ to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set. This follows by comparing each augmented cut with the sum of all added capacities."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$ with root $r\in V$, let $b$ be nonnegative integer masses, let $\eta\ge0$, and let $z\notin V$ be a fresh supersink. Let $T$ be $G$ together with $z$ and an arc $v\to z$ of capacity $\eta\,b(v)$ from each nonroot $v\in V\setminus\{r\}$, and let $X$ be the shore returned by $O$ on $(T,r,z)$. Then:
--   1. $(T,r,z)$ is a valid query;
--   2. the returned cut never exceeds the total added capacity:
--   $$
--   f_T(X)\le \eta\,b(V\setminus\{r\});
--   $$
--   3. $G$ is conditioned at rate $\eta$, that is, $\eta\,b(Y)\le f_G(Y)$ for every $Y\subseteq V\setminus\{r\}$, if and only if equality holds in item 2, i.e. if and only if
--   $$
--   \eta\,b(V\setminus\{r\})\le f_T(X).
--   $$
--
--   So one oracle call decides condition (3) without knowledge of $\lambda$.
--
--   **Formalization Note.** Conditioning is the mission predicate `Conditioned`, and $b(Y)$ is `mass b Y`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, paragraph after Corollary 4.1: 'Attach a supersink and add an arc of capacity eta_d b(v) from each nonroot v to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Cond

theorem conditioning_one_oracle_call (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (z : ℕ) (hz : z ∉ G.vertices)
    (b : ℕ → ℕ) (η : ℝ) (hη : 0 ≤ η) :
    -- attach a supersink z and an arc v → z of capacity η b(v) from each nonroot v
    let T : Network := ⟨insert z G.vertices, G.arcs ++ (G.vertices \ {r}).toList.map
        fun v => (⟨v, z, η * b v⟩ : Arc)⟩
    -- one oracle call from the root to z ...
    let X : Finset ℕ := (O ⟨T, r, z⟩).shore
    -- ... saturates all added arcs (its cut reaches their total capacity) iff G is conditioned
    (⟨T, r, z⟩ : ExactQuery).Valid ∧
    cut T X ≤ η * (mass b (G.vertices \ {r}) : ℝ) ∧
    (Conditioned G r b η ↔ η * (mass b (G.vertices \ {r}) : ℝ) ≤ cut T X) := by sorry

end ChenCapacityTerminals.Exact.Cond
