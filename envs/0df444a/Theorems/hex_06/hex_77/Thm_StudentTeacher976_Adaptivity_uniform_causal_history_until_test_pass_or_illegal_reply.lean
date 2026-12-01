-- Prove2me | Theorems.hex_06.hex_77.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_until_test_pass_or_illegal_reply
-- name    : StudentTeacher976.Adaptivity.uniform_causal_history_until_test_pass_or_illegal_reply
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T18:56:57.260917+00:00
-- url     : https://prove2.me/theorems/06772de3-5ee2-5ad9-a043-b3621c8f3490
-- title:
--   Uniform simulation until a passing test or an illegal teacher reply
-- statement:
--   Let $P$ be a level-$i$ refutable presentation, let $r,q$ be polynomial-time resource functions, and let $f$ be a uniform globally shaped winning student. Fix a causal teacher with a uniform same-level oracle realizer. No reply-legality or honesty premise is imposed on this teacher.
--
--   Let $H_x(j)$ be the actual history after $j$ rounds. There is one globally clocked function $U\in\mathrm{FP}^{\Sigma_i^p}$ returning a positive prefix length $j$ within the effective round budget such that
--
--   $$
--   \begin{gathered}
--   U(x)=\langle x,\langle H_x(j)\rangle\rangle,\qquad 0<j\le r(\max(1,|x|)),\\
--   H_x(j-1)\text{ is legal},\\
--   \bigl[\exists t<j\;\exists k<|f(x,t,H_x(t))|:
--    \varphi(x,f(x,t,H_x(t))_k,\theta(x,t,H_x(t),f(x,t,H_x(t)))_k)\bigr]\\
--   \quad\text{or}\quad H_x(j)\text{ is illegal}.
--   \end{gathered}
--   $$
--
--   Every presentation test in a round strictly before $j-1$ fails. A legal history has exactly the prescribed number of replies in each batch, each of the presentation's exact refutation width. Hence an illegal returned history has its first illegal reply batch at its final round. An illegal shape and a passing test may occur together.
--
--   The result computes an operational stopping prefix for any supplied efficient teacher. It does not construct such a teacher from faithfulness, and it does not infer semantic answer validity from a passing presentation test.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 legal reply lengths, causal students, universal-history winning; Section3.1 pp20–21 terminal handling and Algorithm1 simulation. Derived checked-simulation interface, retaining an explicit efficient teacher and stopping on the first illegal reply instead of assuming teacher legality.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_causal_history_until_test_pass_or_illegal_reply (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    ∃ U : Word → Word,InFP i U ∧ ∀ x,∃ j,0<j ∧ j≤resource r x.length ∧
      U x=tup [x,tup ((H x j).map tup)] ∧
      HistoryShape (j-1) (resource q x.length) (P.refutationLength.eval x.length) (H x (j-1)) ∧
      ((∃ t,t<j ∧ ∃ k,k<(f x t (H x t)).length ∧
        P.test x ((f x t (H x t)).getD k []) ((teacher x t (H x t) (f x t (H x t))).getD k [])) ∨
        ¬HistoryShape j (resource q x.length) (P.refutationLength.eval x.length) (H x j)) ∧
      ∀ s,s+1<j → ∀ k,k<(f x s (H x s)).length →
        ¬P.test x ((f x s (H x s)).getD k []) ((teacher x s (H x s) (f x s (H x s))).getD k []) := by sorry
