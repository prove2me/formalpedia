-- Prove2me | Theorems.hex_27.hex_07.Thm_StudentTeacher976_Adaptivity_canonical_positive_raw_student_gives_advice
-- name    : StudentTeacher976.Adaptivity.canonical_positive_raw_student_gives_advice
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T05:06:47.578142+00:00
-- url     : https://prove2.me/theorems/2707a9a8-70c4-50c6-b147-58ff0ece0409
-- title:
--   Positive raw-block success for the canonical test suffices for advised decision
-- statement:
--   Let $W$ present a language $L$ by bounded witnesses at hierarchy level $i$. Let $r,q$ be admissible round and query functions, and let $P$ be a presentation of the raw auxiliary relation whose test is pointwise equivalent to the canonical auxiliary test. Its refutation length at raw input length $m$ is $m+\ell_W(m)$.
--
--   Let one fixed polynomial-advice $\mathrm{FP}^{\Sigma_i^p}$ program realize a raw student $g$, with the prescribed shape on all legal inputs and histories. Assume its $r(m)$-round, $q(m)$-query winning condition for every raw input $x$ whose block decoder returns an all-positive tuple:
--
--   $$
--   \operatorname{blockInput}_r(x)=X,\qquad
--   \forall a\in X\;\exists w\;\operatorname{ValidWitness}_W(a,w).
--   $$
--
--   Success is against every legal complete reply history on each such input. Assume also polynomially bounded exact fixed points: for some constant $e$ and every $n>0$, there is a $k$ with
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
--   The program and shape requirements are global. The success premise is restricted to decoded positive block inputs. The pointwise canonical-test equivalence and exact refutation width are explicit hypotheses, so this is a result about the source interface.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Section3.1 pp.19–21, raw input length m=nk, coordinate/witness auxiliary predicate, positive tuples and advice construction; AppendixA pp.39–40, exact fixed-point sizes. Derived positive-input-promise refinement of the canonical raw-to-advice bridge, inheriting the explicitly advised student interface. The canonical-test equality is retained as a hypothesis.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.canonical_positive_raw_student_gives_advice (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ→ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (P : RefutablePresentation i (auxiliaryRelation W r))
    (hP : ∀x y z,P.test x y z ↔ auxiliaryTest W r x y z)
    (href : P.refutationLength=Polynomial.X+W.length)
    (g : Student)
    (hg : ∃G:Word→Word,InFPAdvice i G ∧ ∀x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H))
    (hshape : StudentShape P r q g)
    (hwin : ∀x H,(∃X,blockInput r x=some X ∧ ∀a∈X,∃w,ValidWitness W a w) →
      HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
      ∃t,t<resource r x.length ∧ ∃j,j<resource q x.length ∧
        P.test x ((g x t (H.take t)).getD j []) ((H.getD t []).getD j []))
    (hpoints : ∃d:ℕ,∀n:ℕ,0<n → ∃k:ℕ,0<k ∧ k≤(n+1)^d ∧ k=r (n*k)) :
    L∈DeltaPoly i := by sorry
