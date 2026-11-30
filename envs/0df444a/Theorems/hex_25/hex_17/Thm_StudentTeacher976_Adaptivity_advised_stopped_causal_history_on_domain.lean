-- Prove2me | Theorems.hex_25.hex_17.Thm_StudentTeacher976_Adaptivity_advised_stopped_causal_history_on_domain
-- name    : StudentTeacher976.Adaptivity.advised_stopped_causal_history_on_domain
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:32:17.803795+00:00
-- url     : https://prove2.me/theorems/25173e48-5c49-5a0a-ad85-930fd9a69906
-- title:
--   Advised causal histories can be computed only through first passage
-- statement:
--   Let $P$ be a refutable presentation at hierarchy level $i$, with polynomial-time round and query functions $r$ and $q$. Let a student and a full causal teacher each have a same-level oracle realizer with length-uniform polynomial advice. Fix any semantic input domain $D$, without a decidability assumption.
--
--   On inputs in $D$, require the prescribed candidate count and one exact-width reply per candidate only at actual rounds where all preceding candidate–reply tests failed. Assume also that the student wins against every complete legal history on inputs in $D$.
--
--   One globally clocked advised oracle function $U$ then computes a legal actual history prefix ending immediately after the first passing round:
--
--   $$U\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly},\qquad
--   \forall x\in D\;\exists j\le r(|x|):\quad U(x)=\langle x,H_j\rangle.$$
--
--   The prefix contains a passing query, and all tests at rounds $s$ with $s+1<j$ are false. Empty-input budgets use the length-one resource convention. No student-shape assumption outside the specified actual runs, no winning assumption outside $D$, and no teacher legality after success is required. No honesty premise is made, so passage of the test is not asserted to establish validity of the same answer for the underlying relation.
--
--   Advice consists of one polynomially bounded word per raw program-input length. This is the stopped simulation interface for the advised game reductions used in the source's nonuniform decision argument.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal computation; Section3.1 pp20–21 terminal handling and Algorithm1 polynomial-advice simulation. Derived advised operational realization with explicit candidate-count and teacher-legality contracts only before passage and a winning premise restricted to the semantic input domain.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_stopped_causal_history_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (f x t (H x t)).length=resource q x.length) →
    (∀ x∈domain,∀ t,t<resource r x.length →
      (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    (∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) →
    ∃ U : Word → Word,InFPAdvice i U ∧ ∀ x∈domain,∃ j,j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape j (resource q x.length) (P.refutationLength.eval x.length) (H x j) ∧
      (∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := by sorry
