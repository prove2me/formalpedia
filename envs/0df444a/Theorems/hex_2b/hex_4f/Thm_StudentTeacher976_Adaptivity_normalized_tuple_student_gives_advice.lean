-- Prove2me | Theorems.hex_2b.hex_4f.Thm_StudentTeacher976_Adaptivity_normalized_tuple_student_gives_advice
-- name    : StudentTeacher976.Adaptivity.normalized_tuple_student_gives_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:01:10.480135+00:00
-- url     : https://prove2.me/theorems/2b4f5296-587c-5a94-81a4-a54eda5b9b49
-- title:
--   Normalized tuple games give polynomial decision advice
-- statement:
--   Fix a hierarchy level $i$, a language $L$ with bounded witness presentation $W$, and source-admissible round and query functions $r,q$. Let $f$ be one tuple candidate function, implemented on all structured arguments by a single polynomial-time oracle program with polynomial advice.
--
--   Suppose that for every positive decision-input length $n$ and positive tuple width $k$ satisfying
--
--   $$
--   k=r(\max\{1,nk\}),
--   $$
--
--   the function $f$ has the prescribed tuple shape, and its source normalization wins in $k$ rounds with $q(\max\{1,nk\})$ queries against every legal complete history.
--
--   Assume a fixed polynomial exponent $d$ bounds a positive exact fixed point at every positive length:
--
--   $$
--   \forall n\ge1\quad\exists k\quad 1\le k\le(n+1)^d,\qquad k=r(nk).
--   $$
--
--   Then the language has a length-uniform advised decision procedure:
--
--   $$
--   L\in\Delta_{i+1}^p/\mathrm{poly}.
--   $$
--
--   The student's realizer and its advice function are chosen before all tuple inputs, rounds, histories and decision lengths. Advice in the conclusion depends only on the original decision-input length $n$. The empty input is included.
--
--   This is the advice-construction bridge of §3.1 and Algorithm1, with the exact size-conversion data supplied separately. Its premises describe the source's normalized tuple games explicitly. Membership of the underlying relation through an arbitrary different refutation presentation is not substituted for these operational premises. No decision-hardness hypothesis is used in this construction.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp20–21: normalized tuple student, Claim3.1, covering argument and Algorithm1; AppendixA pp39–40 for the separately supplied polynomial exact-size fixed points. Advice-student generalization of that operational decision construction, with one global realizer and all winning/shape conditions explicit.

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.normalized_tuple_student_gives_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ, 0 < n → 0 < k → k = resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      TupleStudentWins W n k (resource q (n*k)) (normalize W f))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by sorry
