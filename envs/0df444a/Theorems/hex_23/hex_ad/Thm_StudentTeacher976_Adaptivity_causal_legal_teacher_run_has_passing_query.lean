-- Prove2me | Theorems.hex_23.hex_ad.Thm_StudentTeacher976_Adaptivity_causal_legal_teacher_run_has_passing_query
-- name    : StudentTeacher976.Adaptivity.causal_legal_teacher_run_has_passing_query
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T14:58:19.341917+00:00
-- url     : https://prove2.me/theorems/23ad133b-fd9f-55ae-9f3d-801a41cc47bf
-- title:
--   A legal causal run of a winning student contains a passing query
-- statement:
--   Let $P$ be a refutable presentation, $f$ a student of the prescribed shape with round and query functions $r,q$, and assume $f$ wins against every complete legal history. Let a causal teacher depend on the input, round, all preceding reply batches and current candidate batch. Form the actual history recursively:
--
--   $$H_0=[],\qquad H_{t+1}=H_t\mathbin{+\!+}[\operatorname{Teacher}(x,t,H_t,f(x,t,H_t))].$$
--
--   Suppose, only along these actual prefixes before the round budget, the teacher supplies one reply per candidate and each reply has the presentation's exact legal width. Then some actual query passes its corresponding reply:
--
--   $$\exists t<r(\max\{1,|x|\})\;\exists j<q(\max\{1,|x|\}):P(x,f(x,t,H_t)_j,\operatorname{Teacher}(x,t,H_t,f(x,t,H_t))_j).$$
--
--   The returned index is also explicitly within the actual candidate batch. No honesty or computability premise is needed to obtain this passing-test conclusion. Honesty can subsequently convert a passing test into a genuine relation answer. The legality premise concerns the actual run rather than arbitrary unreachable teacher contexts.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 universal-history winning and simultaneous candidates seeing only preceding reply batches; Section3.1 pp20–21 actual teacher runs and their simulation. Operational specialization of winning to a causal run with reachable-prefix legality.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.causal_legal_teacher_run_has_passing_query {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    let H : ℕ → List (List Word) := Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ t,t<resource r x.length →
      (teacher x t (H t) (f x t (H t))).length=(f x t (H t)).length ∧
      ∀ z∈teacher x t (H t) (f x t (H t)),z.length=P.refutationLength.eval x.length) →
    ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
      j<(f x t (H t)).length ∧
      P.test x ((f x t (H t)).getD j []) ((teacher x t (H t) (f x t (H t))).getD j []) := by sorry
