-- Prove2me | Theorems.hex_1a.hex_ab.Thm_StudentTeacher976_Adaptivity_unbounded_full_fixed_teacher_executions
-- name    : StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:29:23.667817+00:00
-- url     : https://prove2.me/theorems/1aabae62-e3e8-58ea-bfcd-43be5f4a52f1
-- title:
--   Unbounded full-budget executions against the fixed witness teacher
-- statement:
--   Assume the source decision-class hardness
--
--   $$
--   \Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly},
--   $$
--
--   and fix an admissible round function $r$. There is a language $L\in\Sigma_{i+1}^p$ and a bounded witness presentation $W$ with the following property, simultaneously for every admissible query function $q$.
--
--   Let $f$ be realized by one polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program, with the prescribed shape at every positive exact fixed-point size. For every threshold $N$, there are $n,k>0$ and a $k$-element set $V$ of positive $n$-bit inputs such that
--
--   $$
--   n\ge N,\qquad k=r(nk),\qquad
--   \bigl|\operatorname{Trace}_W(f,q(nk),\operatorname{sort}(V);k)\bigr|=k.
--   $$
--
--   Thus the actual fixed least-witness teacher supplies a nonterminal reply in every one of the lower student's $k$ rounds at arbitrarily large lengths. The language and its witness presentation are chosen before $q$ and the student. No winning premise is imposed on that student. All executions use the source normalized coordinate/witness game; the assertion is about this canonical fixed teacher.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp19–21, hard language, fixed teacher, positive sets and advice contradiction; AppendixA pp39–40, exact polynomial fixed points. Derived operational and asymptotic strengthening of the canonical lower-bound contradiction.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.unbounded_full_fixed_teacher_executions (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n k : ℕ,0<n → 0<k → k=resource r (n*k) →
        TupleStudentShape W n k (resource q (n*k)) f) →
      ∀N : ℕ,∃(n k : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ 0<k ∧ k=r (n*k) ∧
        (∀a∈V,a∈positiveInputs W n) ∧ V.card=k ∧
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length=k := by sorry
