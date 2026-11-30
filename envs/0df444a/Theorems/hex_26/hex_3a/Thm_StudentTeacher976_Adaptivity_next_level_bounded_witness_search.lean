-- Prove2me | Theorems.hex_26.hex_3a.Thm_StudentTeacher976_Adaptivity_next_level_bounded_witness_search
-- name    : StudentTeacher976.Adaptivity.next_level_bounded_witness_search
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T20:47:39.454049+00:00
-- url     : https://prove2.me/theorems/263ab20b-f955-4f5b-a6e1-4be7b8a5bb8c
-- title:
--   Bounded witness search with a uniform failure test
-- statement:
--   Let $i\ge0$ and let $W(x,w)$ be a binary-word predicate whose canonically encoded graph belongs to $\Delta_{i+1}^p$. Fix a polynomial $b$ giving the exact witness length to be searched. There are uniform word algorithms $D,G\in\mathrm{FP}^{\Sigma_{i+1}^p}$ such that, for every input $x$,
--
--   $$
--   |G(x)|=b(|x|),
--   $$
--
--   $$
--   \operatorname{firstbit}(D(x))=1
--   \quad\Longleftrightarrow\quad
--   \exists w\in\{0,1\}^{b(|x|)}\;W(x,w),
--   $$
--
--   and
--
--   $$
--   \operatorname{firstbit}(D(x))=1\quad\Longrightarrow\quad W(x,G(x)).
--   $$
--
--   An empty decision output has first bit zero. No totality assumption is made: on inputs having no witness, the decision bit is zero and the candidate still has the specified width. Zero-width witnesses and the empty input are included. Each algorithm has a fixed oracle language, finite program, and polynomial clock before all inputs are supplied.
--
--   This is the bounded witness version of search-to-decision with a uniform failure test. It provides a total native implementation of partial witness search using one higher oracle level.
--
--   **Formalization Note.** Barak's Algorithm 16.2 is stated for satisfiability under $\mathrm P=\mathrm{NP}$. Here the prefix-extension method is relativized to a fixed $\Sigma_i^p$ verifier oracle; the additional $\Sigma_{i+1}^p$ oracle remains explicit. The result does not supply a same-level or advised finder from the mission's hardness assumption.
-- source:
--   Boaz Barak, Introduction to Theoretical Computer Science, §16.1, Theorem 16.1 and Algorithm 16.2, printed pp.503–505 (PDF pp.3–5), https://files.boazbarak.org/introtcs/lec_14_PvsNP.pdf. Bounded exact-width verifier version and relativization of the prefix-extension algorithm, including inputs without witnesses.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.next_level_bounded_witness_search (i : ℕ) (W : Word → Word → Prop)
    (hW : {s | ∃ x w,s=tup [x,w] ∧ W x w}∈Delta i) (b : Polynomial ℕ) :
    ∃ D G : Word → Word,InFP (i+1) D ∧ InFP (i+1) G ∧
      ∀ x,(G x).length=b.eval x.length ∧
        ((D x).headD false=true ↔ ∃ w : Word,w.length=b.eval x.length ∧ W x w) ∧
        ((D x).headD false=true → W x (G x)) := by sorry
