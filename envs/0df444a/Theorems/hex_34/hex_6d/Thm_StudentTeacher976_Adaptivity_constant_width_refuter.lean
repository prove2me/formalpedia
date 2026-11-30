-- Prove2me | Theorems.hex_34.hex_6d.Thm_StudentTeacher976_Adaptivity_constant_width_refuter
-- name    : StudentTeacher976.Adaptivity.constant_width_refuter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T02:36:00.578064+00:00
-- url     : https://prove2.me/theorems/346d5559-d34a-5e71-a760-f3c89ad17bde
-- title:
--   Constant-width refutations admit an original-level honest reply program
-- statement:
--   Fix a hierarchy level $i$ and a faithful refutable presentation $P$ of a total, polynomially bounded search relation $R$. Suppose its refutation-length polynomial is the constant polynomial $b$, where $b$ is a fixed natural number.
--
--   There is a total function $F\in\mathrm{FP}^{\Sigma_i^p}$ such that for all binary words $x,y$,
--
--   $$
--   |F(x,y)|=b,\qquad
--   P(x,y,F(x,y))\Longrightarrow R(x,y).
--   $$
--
--   Here $P(x,y,z)$ denotes the presentation's efficiently decidable test, and $F$ receives the encoded pair $(x,y)$. Equivalently, on each invalid candidate the program returns a legal refutation. On valid candidates it still returns a word of the exact legal length.
--
--   This is the finite-width case of honest teacher computation for Definitions1.1–1.2. The program may depend on the fixed constant $b$; no polynomial bound in a varying width supplied as input is asserted. This boundary case constructs replies at the original oracle level, without the additional level needed for generic polynomial-width witness search.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission#976 (October2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp.6–7 (faithful exact-length refutation predicates and teacher replies), and Section3.1 p.20 (fixed teacher computation). Derived constant-width case of the teacher-search interface; not a separately numbered theorem or a claim about unbounded polynomial refutation width.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.constant_width_refuter (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (b : ℕ) (hconstant : P.refutationLength=Polynomial.C b) :
    ∃ F : Word → Word,InFP i F ∧ ∀ x y,
      (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
      (P.test x y (F (tup [x,y])) → R x y) := by sorry
