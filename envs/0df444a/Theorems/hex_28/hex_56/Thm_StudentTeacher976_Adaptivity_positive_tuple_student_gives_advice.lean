-- Prove2me | Theorems.hex_28.hex_56.Thm_StudentTeacher976_Adaptivity_positive_tuple_student_gives_advice
-- name    : StudentTeacher976.Adaptivity.positive_tuple_student_gives_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T04:50:08.148483+00:00
-- url     : https://prove2.me/theorems/2856605f-7583-5067-8e78-8e3f770d353f
-- title:
--   All-positive tuple success suffices for the canonical advised decision
-- statement:
--   Let $W$ be a bounded witness presentation of a language $L$ at hierarchy level $i$, and let $r,q$ be the mission's admissible round and query functions. Let one fixed polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize a tuple student $f$ at all sizes.
--
--   For every positive $n,k$ with $k=r(nk)$, assume the prescribed tuple shape on all legal inputs and histories. Assume the normalized student's $k$-round, $q(nk)$-query winning condition for every all-positive input tuple: every coordinate of $X$ has a valid $W$-witness, and success holds against every legal complete reply history.
--
--   Also assume one polynomially bounded fixed-point choice for each positive decision length: there is a constant $e$ such that for every $n>0$ some $k$ satisfies
--
--   $$
--   1\le k\le(n+1)^e,\qquad k=r(nk).
--   $$
--
--   Then
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   The student shape and one advised realization are global; the success premise is restricted to tuples whose coordinates are all positive. The same normalized student handles non-all-positive tuples automatically. No positivity test is added to its program, and the source witness-tuple refutation predicate is retained throughout.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.19–21, normalized coordinate/witness game, positive sets used in Claim3.1, and Algorithm1 advice construction; AppendixA pp.39–40 for fixed-point sizes. Derived positive-input-promise refinement of the platform advised decision interface: the source uses a uniform student, while the inherited formal interface explicitly also permits polynomial advice. Shape and computation remain global; success is required only on all-positive tuples.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.positive_tuple_student_gives_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ, 0 < n → 0 < k → k = resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀X,TupleShape n k X → (∀a,a<X.length → ∃w,ValidWitness W (X.getD a []) w) →
        ∀H,TupleHistoryShape W n k (resource q (n*k)) k H → ∃s,s<k ∧ ∃j,j<resource q (n*k) ∧
          TupleTest W X ((normalize W f X s (H.take s)).getD j [])
            ((H.getD s []).getD j (0,[]))))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by sorry
