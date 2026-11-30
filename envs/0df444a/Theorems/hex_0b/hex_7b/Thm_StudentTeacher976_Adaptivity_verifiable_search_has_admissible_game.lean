-- Prove2me | Theorems.hex_0b.hex_7b.Thm_StudentTeacher976_Adaptivity_verifiable_search_has_admissible_game
-- name    : StudentTeacher976.Adaptivity.verifiable_search_has_admissible_game
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:35:37.094672+00:00
-- url     : https://prove2.me/theorems/0b7bd5fc-d9cd-5b47-8149-c1b1dbe6f344
-- title:
--   Total verifiable search relations admit every admissible game budget
-- statement:
--   Let $i\ge0$ and let $R(x,y)$ be a total binary-word search relation whose encoded graph is decidable in $\Delta_{i+1}^p$. Suppose a polynomial $b$ bounds every permitted answer:
--
--   $$
--   R(x,y)\quad\Longrightarrow\quad |y|\le b(|x|).
--   $$
--
--   For every pair of round and query functions satisfying the mission's source-admissibility conditions, there is a faithful presentation and a uniform student with those budgets:
--
--   $$
--   R\in\mathrm{ST}^{\Sigma_i^p}[r,q].
--   $$
--
--   The result includes empty inputs, uses the length-one resource convention there, and requires no hardness or selector assumption on $R$. In fact the construction uses only positivity and polynomial-time computability of the resources together with eventual availability of two rounds; admissibility supplies these properties.
--
--   The presentation may encode an efficiently checkable valid answer in a failing teacher reply. This is a statement about the underlying relation through existence of a faithful presentation. It does not assert that the direct zero-width verifier presentation admits an efficient winning student. In particular, a hard total verifier task itself cannot witness the main theorem's noninclusion, since membership in the right-hand class already holds.
--
--   **Formalization Note.** This is a derived certified-presentation construction under Definitions1.1–1.2, with finite initial input lengths handled by a fixed finite lookup table, rather than a separately numbered source lemma.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), Definitions1.1–1.2 pp.6–7, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived certified-presentation construction for total deterministic-oracle verifiers, using the mission’s Proved total certified-refinement resource interface and the unbounded-round condition of Theorem1.4 p.7.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.verifiable_search_has_admissible_game (i : ℕ) (R : SearchRelation)
    (hR : {s | ∃ x y,s=tup [x,y] ∧ R x y}∈Delta i)
    (htotal : ∀ x,∃ y,R x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,R x y → y.length≤b.eval x.length)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q) :
    R∈ST i r q := by sorry
