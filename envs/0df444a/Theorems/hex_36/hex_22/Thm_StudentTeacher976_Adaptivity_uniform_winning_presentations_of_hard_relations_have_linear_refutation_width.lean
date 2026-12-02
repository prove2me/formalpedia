-- Prove2me | Theorems.hex_36.hex_22.Thm_StudentTeacher976_Adaptivity_uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
-- name    : StudentTeacher976.Adaptivity.uniform_winning_presentations_of_hard_relations_have_linear_refutation_width
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T16:08:28.51137+00:00
-- url     : https://prove2.me/theorems/362281f6-31ee-55a6-be5e-153986256034
-- title:
--   Uniform winning presentations of uniformly hard relations need nonconstant refutation width
-- statement:
--   Fix a hierarchy level $i$, a relation $R$ with a faithful level-$i$ presentation $P$, and assume explicitly that no uniform selector solves $R$:
--
--   $$\neg\exists S\in\mathrm{FP}^{\Sigma_i^p}\quad\forall x\ R(x,S(x)).$$
--
--   If a uniform level-$i$ student has the prescribed shape and wins $P$ at polynomial-time unary resource functions $r,q$, then its refutation-width polynomial is nonconstant:
--
--   $$c_P\ne b\qquad(b\in\mathbb N).$$
--
--   Under the published natural-coefficient polynomial convention for exact reply widths, it follows that
--
--   $$\forall n\ge0\quad n\le c_P(n).$$
--
--   No advice-hardness assumption is imposed: an advised selector for $R$ may or may not exist. The student and the forbidden selector are both uniform. No hierarchy decision-hardness assumption is used to derive this search premise.
--
--   This supplies a necessary presentation-width condition under the same uniform search-hardness hypothesis used in the mission's remaining hard-task branch. It does not construct a separating relation or translate between arbitrary presentations.
--
--   **Formalization Note.** The displayed linear inequality uses natural coefficients of the width polynomial. It is not asserted for arbitrary rational-coefficient or other integer-valued exact length functions outside that convention.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission #976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions 1.1–1.2 pp.6–7 polynomial refutation widths and uniform students, and §3.1 pp.19–21 simulation using computable teacher replies. Derived uniform width obstruction from constant-width exhaustive refutation and same-level honest-teacher simulation; the numerical consequence uses the published natural-coefficient width convention.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_winning_presentations_of_hard_relations_have_linear_refutation_width (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : ¬∃ S : Word→Word,InFP i S ∧ ∀ x,R x (S x))
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : UniformStudent i f)
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    (¬∃ b : ℕ,P.refutationLength=Polynomial.C b) ∧ ∀ n,n≤P.refutationLength.eval n := by sorry
