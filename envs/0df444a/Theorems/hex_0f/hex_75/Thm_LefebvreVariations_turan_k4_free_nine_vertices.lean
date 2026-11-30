-- Prove2me | Theorems.hex_0f.hex_75.Thm_LefebvreVariations_turan_k4_free_nine_vertices
-- name    : LefebvreVariations.turan_k4_free_nine_vertices
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T07:31:58.029559+00:00
-- url     : https://prove2.me/theorems/0f752dc0-2093-4b0c-8340-eb41948da094
-- title:
--   Lefebvre's variations, No. 312 — on a theme by Turán: a 3-uniform hypergraph on 9 vertices with no K_4^(3) has at most 54 edges
-- statement:
--   $$\forall H\subseteq \tbinom{[9]}{3}:\quad \bigl(\nexists S\subseteq[9],\ |S|=4,\ \tbinom{S}{3}\subseteq H\bigr)\ \Longrightarrow\ |H|\le 54.$$
--
--   Every family of triples of an 9-element set in which no 4 points span all 4 of their triples has at most $54$ members. The bound is sharp: Turán's construction with parts of sizes $3,3,3$ (transversal triples plus triples with two points in one part and one in the next part, cyclically) has exactly $54$ triples. Together with the values $3,7,14,23$ for $n=4,\dots,7$, this extends the table of exact values of Turán's problem.
--
--   **Formalization Note** `H : Finset (Finset (Fin 9))` with every member of cardinality $3$ and no `S` with `S.card = 4 ∧ S.powersetCard 3 ⊆ H`, exactly as in `turan_problem_3_uniform`; the conclusion is `H.card ≤ 54`.
--
--   **Why this is a variation.** This is a variation of the open Turán problem for 3-uniform hypergraphs (platform problem turan_problem_3_uniform), whose parent asks for the asymptotic density of K_4^(3)-free triple systems. It is the exact finite value at n = 9, in the parent's own definitions (triples as Finset, forbidden S with S.powersetCard 3 ⊆ H), and extends the sizes n = 6, 7 already drafted. The exact value was computed here (solver-proved optimal, not taken from the literature). A prover can settle it by a finite search (or from the n = 8 case by averaging). No formal link to the asymptotic statement is claimed.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   P. Turan (1941), Turan's hypergraph problem, as in the platform problem turan_problem_3_uniform. The exact values ex(n)=3,7,14,23,36,54 for n=4,...,9 were computed here with a CP-SAT model proved OPTIMAL (maximise the number of triples subject to at most 3 triples inside every 4-set), and the lower bound is Turan's construction (parts 3,3,2 for n=8; 3,3,3 for n=9); the bound for n=9 also follows from n=8 by averaging over deleted vertices. These values were not confirmed in the literature (cited from memory: Turan's construction conjectured optimal; no table located).

import Mathlib

set_option autoImplicit false

namespace LefebvreVariations

theorem turan_k4_free_nine_vertices (H : Finset (Finset (Fin 9)))
    (h3 : ∀ e ∈ H, e.card = 3)
    (hK4 : ¬∃ S : Finset (Fin 9), S.card = 4 ∧ S.powersetCard 3 ⊆ H) :
    H.card ≤ 54 := by
  sorry

end LefebvreVariations
