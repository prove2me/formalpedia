-- Prove2me | Theorems.hex_0d.hex_f7.Thm_ChenCapacityTerminals_Exact_Sched_global_min_all_terminals
-- name    : ChenCapacityTerminals.Exact.Sched.global_min_all_terminals
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:59:31.28374+00:00
-- url     : https://prove2.me/theorems/0df7553b-8d47-4eec-866f-0026e77ceec4
-- title:
--   Global minimum cut from oracle shores of all $r$-$t$ queries in $G$ and $G^{\mathrm{rev}}$
-- statement:
--   This is the global reduction at the end of Section 4 of the source, combined with the all-terminal batch of its final stage ("If $g=1$, let $J$ consist of all remaining nonroot vertices"), stated with a lawful exact oracle. The source says: "For a global cut, run the rooted algorithm on $G$ and $G^{\mathrm{rev}}$ with the same arbitrary root. Every directed cut either has its sink side excluding $r$ in the original graph or has its complementary sink side excluding $r$ in the reversal. Reversing the second result back and taking the cheaper candidate gives a global minimum cut."
--
--   Let $O$ be a lawful exact oracle, let $G$ be a valid directed network on $V$, and let $r\in V$ with $V\setminus\{r\}\ne\emptyset$. For every nonroot $t$, take:
--   - the shore $X_t$ returned by $O$ on the query $(G,r,t)$;
--   - the shore $Y_t$ returned by $O$ on the query $(G^{\mathrm{rev}},r,t)$.
--
--   Let the candidates be all $X_t$ together with all complements $V\setminus Y_t$. Then:
--   1. a cheapest candidate, measured by $f_G$, exists;
--   2. every cheapest candidate is a global minimum cut of $G$: a proper nonempty subset $X\subsetneq V$ with $f_G(X)\le f_G(Z)$ for every proper nonempty $Z$.
--
--   **Formalization Note.** $G^{\mathrm{rev}}$ is `reverseNetwork G`, lawfulness is `LawfulExactOracle`, and global optimality is `OptimalGlobal`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, schedule step 2 ('let J consist of all remaining nonroot vertices') and the paragraph after the proof of Theorem 1.1 ('run the rooted algorithm on G and G^rev ... taking the cheaper candidate gives a global minimum cut').

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Sched

theorem global_min_all_terminals (O : ExactQuery → ExactAnswer) (hO : LawfulExactOracle O)
    (G : Network) (hV : G.Valid) (r : ℕ) (hr : r ∈ G.vertices) (hn : (G.vertices.erase r).Nonempty) :
    -- candidates: the shores of r-to-t queries in G, and the complements of the shores of
    -- r-to-t queries in the reversal, over all nonroots t
    let cands : Finset (Finset ℕ) :=
      (G.vertices.erase r).image (fun t => (O ⟨G, r, t⟩).shore) ∪
      (G.vertices.erase r).image (fun t => G.vertices \ (O ⟨reverseNetwork G, r, t⟩).shore)
    -- a cheapest candidate exists, and every cheapest candidate is a global minimum cut
    (∃ X ∈ cands, ∀ Y ∈ cands, cut G X ≤ cut G Y) ∧
    ∀ X ∈ cands, (∀ Y ∈ cands, cut G X ≤ cut G Y) → OptimalGlobal G X := by sorry

end ChenCapacityTerminals.Exact.Sched
