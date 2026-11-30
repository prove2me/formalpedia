-- Prove2me | Theorems.hex_39.hex_03.Thm_StudentTeacher976_Adaptivity_canonical_adaptivity_separation_all_parallel_budgets
-- name    : StudentTeacher976.Adaptivity.canonical_adaptivity_separation_all_parallel_budgets
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:51:09.011658+00:00
-- url     : https://prove2.me/theorems/3903860b-df11-58e3-97d7-43a32e2a29a2
-- title:
--   One canonical witness relation defeats every parallel-query budget
-- statement:
--   Fix a hierarchy level $i$, and assume that $\Sigma_{i+1}^p$ is not contained in $\Delta_{i+1}^p/\mathrm{poly}$. For every source-admissible nondecreasing, unbounded, sublinear polynomial-time round function $r$, there is one total bounded search relation $R$ and one faithful canonical presentation $P$ such that
--
--   $$
--   P\text{ has a uniform }(r+1,1)\text{ winning student},
--   $$
--
--   and, for every positive polynomially bounded polynomial-time query function $q$,
--
--   $$
--   P\text{ has no advised }(r,q)\text{ winning student}.
--   $$
--
--   The relation and presentation are chosen before $q$. Advice, when allowed on the lower-budget side, is polynomially bounded and depends only on the encoded input length. Winning, candidate bounds and legal histories have the mission's operational definitions, including their conventions at the empty input.
--
--   This is the simultaneous-in-$q$ canonical-presentation consequence of the construction in §3.1. The hard language and its witness predicate determine the witness-tuple relation using only $r$; the parallel-query bound enters the advice construction after the relation has been fixed. The assertion concerns that one presentation and does not exclude different presentations of the same underlying relation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 pp19–21: the relation and fixed witness predicate on p19 precede the q-dependent normalization and advice on pp20–21; AppendixA pp39–40. Canonical-presentation consequence, with the advised lower-student extension.

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.canonical_adaptivity_separation_all_parallel_budgets (i : ℕ)
    (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i)
    (r : ℕ → ℕ) (hr : AdmissibleRounds r) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R),
      (∃ g : Student, UniformStudent i g ∧
        StudentShape P (fun m => r m+1) (fun _ => 1) g ∧
        StudentWins P (fun m => r m+1) (fun _ => 1) g) ∧
      ∀ q : ℕ → ℕ, AdmissibleQueries q →
        ¬ ∃ g : Student,
          (∃ G : Word → Word, InFPAdvice i G ∧ ∀ x t H,
            G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) ∧
          StudentShape P r q g ∧ StudentWins P r q g := by sorry
