-- Prove2me | Theorems.hex_26.hex_d7.Thm_StudentTeacher976_Adaptivity_advice_reachable_teacher_selector
-- name    : StudentTeacher976.Adaptivity.advice_reachable_teacher_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:43:57.428384+00:00
-- url     : https://prove2.me/theorems/26d75d67-5b68-51b3-a4c9-f5e0731658aa
-- title:
--   An advised teacher honest on the actual run yields an advised selector
-- statement:
--   Fix a hierarchy level $i$, a faithful refutation presentation $P$ of a total polynomially bounded search relation $R$, and polynomial-time length functions $r,q$. Let $\varphi$ be the presentation test and $b(|x|)$ its exact refutation width.
--
--   Suppose a winning student $f$ and a teacher $\tau(x,C)$ are each implemented by a fixed $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ program on their encoded arguments. Each program has its own polynomial advice bound, and its advice depends only on the length of that program's encoded input. Define their actual reply history by
--
--   $$
--   H_0(x)=[],\qquad H_{t+1}(x)=H_t(x)\mathbin{+\!+}[\tau(x,f(x,t,H_t(x)))].
--   $$
--
--   At every actual round within the effective resource budget, require that the teacher returns exactly the prescribed number of replies, each of length $b(|x|)$. Require pointwise honesty only along this run: a passing candidate and its corresponding reply satisfy
--
--   $$
--   \varphi(x,y,z)\quad\Longrightarrow\quad R(x,y).
--   $$
--
--   Then the relation has a selector with length-uniform polynomial advice:
--
--   $$
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\ \forall x\ R(x,F(x)).
--   $$
--
--   The selector has one program and one polynomial advice bound fixed before all inputs; the same advice string works for every original input of any given length. No global decision procedure for $R$ is assumed. The teacher need not be legal or honest off the actual trajectory, and pointwise honesty concerns the particular accepted candidate rather than only its whole batch.
--
--   This is a nonuniform operational witnessing consequence of the source game definition. Computability with polynomial advice for the teacher is an additional hypothesis; the source teacher is unrestricted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 and §3.1 pp19–21 (causal interaction and advice-based simulation). Derived nonuniform witnessing consequence with explicit polynomial-advice programs for student and teacher and pointwise honesty on their actual run; these are added premises, not restrictions on the unrestricted source teacher.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advice_reachable_teacher_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word, AdviceComputations.InFPAdvice i G ∧
      ∀ x t H, G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H)) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word, AdviceComputations.InFPAdvice i T ∧
      ∀ x C, T (tup [x,tup C]) = tup (teacher x C))
    (H : Word → ℕ → List (List Word))
    (hH0 : ∀ x, H x 0 = [])
    (hHsucc : ∀ x t, H x (t+1) = H x t ++ [teacher x (f x t (H x t))])
    (hwidth : ∀ x t, t < resource r x.length →
      (teacher x (f x t (H x t))).length = resource q x.length ∧
      ∀ z ∈ teacher x (f x t (H x t)), z.length = P.refutationLength.eval x.length)
    (hsound : ∀ x t, t < resource r x.length → ∀ j, j < resource q x.length →
      P.test x ((f x t (H x t)).getD j [])
        ((teacher x (f x t (H x t))).getD j []) →
      R x ((f x t (H x t)).getD j [])) :
    ∃ F : Word → Word, AdviceComputations.InFPAdvice i F ∧ ∀ x, R x (F x) := by sorry
