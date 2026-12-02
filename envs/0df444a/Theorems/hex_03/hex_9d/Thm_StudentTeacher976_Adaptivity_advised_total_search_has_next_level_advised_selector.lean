-- Prove2me | Theorems.hex_03.hex_9d.Thm_StudentTeacher976_Adaptivity_advised_total_search_has_next_level_advised_selector
-- name    : StudentTeacher976.Adaptivity.advised_total_search_has_next_level_advised_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:54:32.13234+00:00
-- url     : https://prove2.me/theorems/039db24e-857a-54ef-807b-8fbcc4d24261
-- title:
--   Advised total-search verification yields a bounded next-level advised selector
-- statement:
--   Fix $i\ge0$, a search relation $T(x,y)$, and a polynomial $b\in\mathbb N[X]$. Suppose the canonical pair graph is decidable with original-level polynomial advice,
--
--   $$\{\langle x,y\rangle:T(x,y)\}\in\Delta_{i+1}^p/\mathrm{poly},$$
--
--   and each input has at least one valid answer within the bound:
--
--   $$\forall x\ \exists y\quad T(x,y)\ \land\ |y|\le b(|x|).$$
--
--   Then there is one advised next-level word function
--
--   $$G\in\mathrm{FP}^{\Sigma_{i+1}^p}/\mathrm{poly}$$
--
--   such that
--
--   $$\forall x\quad T(x,G(x))\ \land\ |G(x)|\le b(|x|).$$
--
--   Only one bounded valid answer per input is required; other valid answers need not obey the bound. The output is computed by one fixed globally clocked oracle machine with one polynomially bounded advice word for each original input length, including on the empty input.
--
--   This extends the usual next-level total-search selector to advised verification and answers of variable bounded length. Padding stores each answer's length and data in a fixed-width code. It preserves the additional oracle level and does not provide an original-level selector without a separate containment assumption.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.1 p6 total polynomially bounded search, §3.1 pp20–21 advised verification and stored bounded witnesses. Derived advised-verification extension of bounded total-search selection, using exact padding; the standard decision/search source is Arora–Barak, Computational Complexity, January2007 web draft, §2.5 Theorem2.19 printedp2.17 (PDF55), https://theory.cs.princeton.edu/complexity/book.pdf. One bounded answer per input suffices and the additional oracle level is explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_total_search_has_next_level_advised_selector (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈DeltaPoly i) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,T x y ∧ y.length≤b.eval x.length) :
    ∃ G : Word→Word,InFPAdvice (i+1) G ∧ ∀ x,T x (G x) ∧ (G x).length≤b.eval x.length := by sorry
