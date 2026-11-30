-- Prove2me | Theorems.hex_37.hex_27.Thm_ChenCapacityTerminals_Exact_Sched_cheapest_candidate_optimal
-- name    : ChenCapacityTerminals.Exact.Sched.cheapest_candidate_optimal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:56:35.313622+00:00
-- url     : https://prove2.me/theorems/3727c027-26fe-5eb6-8886-c1da3417875f
-- title:
--   Theorem 1.1: the cheapest reported candidate over all scales is a rooted optimum
-- statement:
--   This is the final selection step in the proof of Theorem 1.1 of the source: "All reported candidates, even at an incorrect guess, are original cuts. Selecting the cheapest over all scales proves rooted correctness."
--
--   Let $G$ be a directed network with root $r$, and let $C_1,\dots,C_k$ be the list of candidate sink sides reported over all scales. Suppose:
--   1. every candidate is an original rooted sink side (nonempty, contained in $V$, avoiding $r$);
--   2. at least one candidate is a rooted optimum. This is the case at a good scale, where the batch recovers a minimum cut.
--
--   Then a cheapest candidate exists, and every candidate $C$ with $f(C)\le f(D)$ for all candidates $D$ is a rooted optimum:
--   $$
--   f(C)=\lambda=\min_{\emptyset\ne Y\subseteq V\setminus\{r\}}f(Y).
--   $$
--
--   **Formalization Note.** Rooted sides are the mission predicate `RootSide`, and optimality is `OptimalRoot`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, proof of Theorem 1.1: 'All reported candidates, even at an incorrect guess, are original cuts. Selecting the cheapest over all scales proves rooted correctness.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem cheapest_candidate_optimal (G : Network) (r : ℕ) (cands : List (Finset ℕ))
    -- every reported candidate is an original rooted sink side ...
    (hside : ∀ C ∈ cands, RootSide G r C)
    -- ... and the candidates of the good scale include a rooted optimum
    (hopt : ∃ S ∈ cands, OptimalRoot G r S) :
    -- the cheapest candidate exists and every cheapest candidate is a rooted optimum
    (∃ C ∈ cands, ∀ D ∈ cands, cut G C ≤ cut G D) ∧
    ∀ C ∈ cands, (∀ D ∈ cands, cut G C ≤ cut G D) → OptimalRoot G r C := by sorry

end ChenCapacityTerminals.Exact.Sched
