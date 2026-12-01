-- Prove2me | Theorems.hex_21.hex_8a.Thm_StudentTeacher976_Adaptivity_uniform_history_test_verifier
-- name    : StudentTeacher976.Adaptivity.uniform_history_test_verifier
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:50:31.378574+00:00
-- url     : https://prove2.me/theorems/218ade9c-5f10-501c-89b8-ba669c7d1e42
-- title:
--   Uniform verification of the presentation tests on a supplied history
-- statement:
--   Let $P$ be a level-$i$ refutable presentation with test predicate $\varphi$, and let $f$ be a uniform causal student. There is a uniform function $C\in\mathrm{FP}^{\Sigma_i^p}$ such that, for every input $x$ and every finite sequence $H$ of reply batches,
--
--   $$
--   C(\langle x,\langle H\rangle\rangle)_0=1
--   \quad\Longleftrightarrow\quad
--   \exists t<|H|\;\exists j<|f(x,t,H_{<t})|:
--   \varphi\bigl(x,f(x,t,H_{<t})_j,H_{t,j}\bigr).
--   $$
--
--   The left side uses the first output bit, defaulting to zero for an empty output. Reply and candidate indexing use the specified empty-word default. Neither history legality nor a round budget, a winning premise, or a teacher program is required. The machine is polynomially clocked in the length of its encoded supplied history and is defined on malformed strings as well.
--
--   This interface verifies the operational disjunction in Definition 1.2 on a supplied history. It checks presentation tests; it does not certify the semantic validity of an answer for the underlying relation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 causal polynomial-time student and parallel test disjunction; Section3.1 pp20–21 simulation and Algorithm1. Derived verification interface for the presentation-test disjunction on an arbitrary supplied history, with complexity measured in its full encoding length.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_history_test_verifier (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (hf : UniformStudent i f) :
    ∃ C : Word → Word,InFP i C ∧ ∀ (x : Word) (H : List (List Word)),
      (C (tup [x,tup (H.map tup)])).headD false=true ↔
      ∃ t,t<H.length ∧ ∃ j,j<(f x t (H.take t)).length ∧
        P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by sorry
