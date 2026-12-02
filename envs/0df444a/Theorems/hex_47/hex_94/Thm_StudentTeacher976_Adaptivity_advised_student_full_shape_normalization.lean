-- Prove2me | Theorems.hex_47.hex_94.Thm_StudentTeacher976_Adaptivity_advised_student_full_shape_normalization
-- name    : StudentTeacher976.Adaptivity.advised_student_full_shape_normalization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:56:44.850841+00:00
-- url     : https://prove2.me/theorems/4794389b-bc3c-5b21-9720-f6604b1f2441
-- title:
--   Advised students admit full shape normalization at the same oracle level
-- statement:
--   Fix $i\ge0$, a faithful level-$i$ refutable presentation $P$ of $R$, polynomial-time unary round and query functions $r,q$, and ANY student $f$ with a globally clocked original-level polynomial-advice realizer. No shape or winning condition on $f$ is assumed.
--
--   There exists a student $g$ with a polynomial-advice realizer at the SAME oracle level satisfying the full prescribed student shape:
--
--   1. Before the round budget, every legal prefix yields exactly the prescribed number of candidates, and one polynomial bounds the length of every such candidate on every input.
--   2. At and after the round budget, the output batch is empty for every history.
--
--   Every indexed candidate relevant to winning is preserved:
--
--   $$t<r(\max\{1,|x|\}),\quad j<q(\max\{1,|x|\})
--   \quad\Longrightarrow\quad g(x,t,H)_j=f(x,t,H)_j,$$
--
--   with the published empty-word default for indexing. Consequently,
--
--   $$\operatorname{StudentWins}(P,r,q,g)
--   \quad\Longleftrightarrow\quad
--   \operatorname{StudentWins}(P,r,q,f).$$
--
--   The normalized realizer has one fixed oracle program, a global polynomial clock on all serialized inputs and one polynomially bounded advice word for each serialized input length. The presentation, relation and refutation strings do not change. Empty raw inputs use the existing length-one resource convention; zero resource values are permitted.
--
--   This makes the usual student-shape conventions effective for advised students without adding an oracle level. It does not translate between different faithful presentations.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 fixed query counts, polynomial-time students and rejection after the round budget; §3.1 pp20–21 length-uniform advice simulation. Derived full-shape normalization for the advised-student extension, using global operational output bounds and exact query padding/truncation. The same presentation is retained and the existing default-index semantics are explicit.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_student_full_shape_normalization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H)) :
    ∃ g : Student,
      (∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
        G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) ∧
      StudentShape P r q g ∧
      (∀ x t H j,t<resource r x.length → j<resource q x.length →
        (g x t H).getD j []=(f x t H).getD j []) ∧
      (StudentWins P r q g ↔ StudentWins P r q f) := by sorry
