-- Prove2me | Theorems.hex_12.hex_ce.Thm_StudentTeacher976_Adaptivity_advice_honest_teacher_selector
-- name    : StudentTeacher976.Adaptivity.advice_honest_teacher_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:52:09.610391+00:00
-- url     : https://prove2.me/theorems/12ce3e12-b387-44b9-af7b-00b728149436
-- title:
--   Selection by simulating an honest teacher with polynomial advice
-- statement:
--   Fix a hierarchy level $i$, a total polynomially bounded search relation $R$, and one faithful refutation presentation $P$, with test $\varphi$ and exact refutation-width polynomial $b$. Let $r,q$ be polynomial-time unary length functions. Suppose a student with polynomial advice has the required shape and wins the $(r,q)$ game for $P$. Its one oracle program computes every student interface using an advice string depending only on the length of that interface.
--
--   Assume a batch teacher $\eta$ is also computed by one fixed $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ function on encoded pairs $(x,C)$. For every candidate batch $C=(y_j)_{j<k}$, it returns exactly $k$ replies $(z_j)_{j<k}$, all of length $b(|x|)$, and satisfies
--
--   $$
--   \bigl(\exists j<k\;\varphi(x,y_j,z_j)\bigr)
--   \quad\Longrightarrow\quad
--   \exists y\in C\;R(x,y).
--   $$
--
--   Then $R$ has a selector with polynomial advice:
--
--   $$
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}\quad\forall x\;R(x,F(x)).
--   $$
--
--   The selector has one fixed program, polynomial clock and polynomial advice bound. Its advice depends only on the original input length and works for every input of that length. No assumption that $R$ itself is efficiently decidable is needed: singleton teacher replies give a decision procedure with advice.
--
--   This is a derived conditional simulation principle related to Definition1.2 and Algorithm1 of the source. The teacher-computability premise is explicit and is not asserted for an arbitrary teacher from the source model. The lemma preserves the presentation, raw input lengths, empty input and exact reply widths.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and Algorithm1 p21. Derived conditional oracle-game simulation principle, with explicit polynomial-advice computational hypotheses on both student and honest teacher; these are not extra hypotheses of Theorem1.4.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.advice_honest_teacher_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : ∃ G : Word → Word,AdviceComputations.InFPAdvice i G ∧
      ∀ x t H,G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H)) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,AdviceComputations.InFPAdvice i T ∧ ∀ x C,T (tup [x,tup C])=tup (teacher x C))
    (hwidth : ∀ x C,(teacher x C).length=C.length ∧
      ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x C).getD j [])) →
      ∃ y∈C,R x y) :
    ∃ F : Word → Word,AdviceComputations.InFPAdvice i F ∧ ∀ x,R x (F x) := by sorry
