-- Prove2me | Theorems.hex_08.hex_26.Thm_StudentTeacher976_Adaptivity_advised_causal_teachers_have_superpolynomial_preterminal_failures
-- name    : StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_preterminal_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:40:33.596377+00:00
-- url     : https://prove2.me/theorems/0826a111-3367-5b28-8661-d516caf8c0e2
-- title:
--   Selector-hard search forces superpolynomial teacher failures before first passage
-- statement:
--   Let $P$ present a total refutable search relation $R$ at hierarchy level $i$, and assume $R$ has no selector in $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$. Fix polynomial-time round and query functions and an advised student of the prescribed shape that wins against every complete legal history. Let a causal teacher have an advised same-level oracle realizer.
--
--   Call an input good when both actual-run contracts hold at every round whose predecessors all had only failed tests: the teacher supplies one exact-width reply per actual candidate, and every current candidate passing its corresponding reply is a valid answer for $R$.
--
--   For every polynomial $p$ and threshold $N$, there is a positive length $n\ge N$ and a finite set $V$ of distinct $n$-bit inputs such that
--
--   $$|V|>p(n),\qquad\forall x\in V,\quad x\text{ is not good}.$$
--
--   Thus legality or honesty must fail before or at first passage on more than polynomially many inputs at arbitrarily large lengths. Failures occurring only after an earlier passing round do not count. No efficient teacher is inferred from faithfulness; advised selector nonexistence is an explicit premise.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 universally winning games; Section3.1 pp20–21 terminal handling and polynomial-advice simulation; AppendixA pp39–40 sufficiently large lengths and finite exceptions. Derived quantitative obstruction combining selector extraction through first passage with sparse-error repair for bounded total search. The no-advised-selector hypothesis is explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_causal_teachers_have_superpolynomial_preterminal_failures (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬ ∃ S : Word → Word,InFPAdvice i S ∧ ∀ x,R x (S x))
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    let Good : Word → Prop := fun x =>
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
        ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) ∧
      (∀ t,t<resource r x.length →
        (∀ s,s<t → ∀ j,j<(f x s (H x s)).length →
          ¬P.test x ((f x s (H x s)).getD j []) ((teacher x s (H x s) (f x s (H x s))).getD j [])) →
        ∀ j,j<(f x t (H x t)).length →
        P.test x ((f x t (H x t)).getD j []) ((teacher x t (H x t) (f x t (H x t))).getD j []) →
          R x ((f x t (H x t)).getD j []))
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧ (∀ x∈V,x.length=n ∧ ¬ Good x) ∧ p.eval n<V.card := by sorry
