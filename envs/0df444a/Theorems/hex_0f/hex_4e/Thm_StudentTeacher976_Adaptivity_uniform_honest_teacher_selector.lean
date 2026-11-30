-- Prove2me | Theorems.hex_0f.hex_4e.Thm_StudentTeacher976_Adaptivity_uniform_honest_teacher_selector
-- name    : StudentTeacher976.Adaptivity.uniform_honest_teacher_selector
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:34:26.687128+00:00
-- url     : https://prove2.me/theorems/0f4ed560-21e1-5571-9c6c-8ca49d28c603
-- title:
--   Uniform selection by simulating a computable honest teacher
-- statement:
--   Fix a hierarchy level $i$, a total polynomially bounded search relation $R$, and one faithful refutation presentation $P$, whose test is $\varphi$ and whose exact refutation width is the polynomial $b$. Let $r,q$ be polynomial-time unary length functions. Suppose a uniform $\mathrm{FP}^{\Sigma_i^p}$ student has the required shape and wins the $(r,q)$ game for $P$.
--
--   Assume also a batch teacher $\eta$, computed by one fixed $\mathrm{FP}^{\Sigma_i^p}$ function on encoded pairs $(x,C)$, has the following properties for every candidate batch $C=(y_j)_{j<k}$. It returns exactly $k$ replies $(z_j)_{j<k}$, all of exact length $b(|x|)$, and
--
--   $$
--   \bigl(\exists j<k\;\varphi(x,y_j,z_j)\bigr)
--   \quad\Longrightarrow\quad
--   \exists y\in C\;R(x,y).
--   $$
--
--   Thus whenever the batch contains no valid answer, the teacher refutes every query. Its replies need not identify which candidate is valid when the batch does contain one.
--
--   Then the relation has a uniform selector in the student's oracle class:
--
--   $$
--   \exists F\in\mathrm{FP}^{\Sigma_i^p}\quad\forall x\;R(x,F(x)).
--   $$
--
--   This isolates the computational simulation principle underlying Algorithm1 on p.21. Computability of the honest teacher is an explicit additional hypothesis of this lemma; the source game model places no computational restriction on teachers. The presentation and raw input lengths are unchanged, and the conclusion includes the empty input and every bit-string encoding.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 and §3.1 Algorithm1 p21 (simulate the game, verify a generated witness). Derived uniform simulation principle with an explicit FP^(Sigma_i) honest-teacher hypothesis; it is not an extra assumption of Theorem1.4.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_honest_teacher_selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (hwin : StudentWins P r q f) (teacher : Word → List Word → List Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x C,T (tup [x,tup C])=tup (teacher x C))
    (hwidth : ∀ x C,(teacher x C).length=C.length ∧
      ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length)
    (hsound : ∀ x C,(∃ j,j<C.length ∧ P.test x (C.getD j []) ((teacher x C).getD j [])) →
      ∃ y∈C,R x y) :
    ∃ F : Word → Word,InFP i F ∧ ∀ x,R x (F x) := by sorry
