-- Prove2me | Theorems.hex_41.hex_bb.Thm_StudentTeacher976_Adaptivity_advised_winning_games_have_next_level_advised_selectors
-- name    : StudentTeacher976.Adaptivity.advised_winning_games_have_next_level_advised_selectors
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T14:13:01.365158+00:00
-- url     : https://prove2.me/theorems/41bbb223-624a-56a9-bbad-d4a0bf009100
-- title:
--   Advised winning students admit next-level advised search selectors
-- statement:
--   Fix a hierarchy level $i$, an underlying total bounded search relation $R$, and a faithful original-level refutable presentation $P$ of $R$. Let $r,q$ be polynomial-time unary length functions. Suppose a student has one original-level polynomial-advice realizer on its serialized input, has the prescribed candidate shape, and wins against every complete legal reply history for $P$.
--
--   Then $R$ has a globally correct next-level advised selector:
--
--   $$\exists S\in\mathrm{FP}^{\Sigma_{i+1}^p}/\mathrm{poly}\quad
--   \forall x\ R(x,S(x)).$$
--
--   The student's realizer receives the original input, the encoded round and all preceding reply batches. Its advice is shared by serialized calls of the same length. The resulting selector has one polynomially bounded advice word for each original input length and one fixed globally clocked oracle program. The original presentation, exact reply widths and underlying relation are preserved.
--
--   This is the advised-student extension of the game search upper bound. Only one additional oracle level is used. It does not infer an original-level efficient teacher or an original-level selector from winning.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 universal-history games and causal students, §3.1 pp20–21 fixed oracle/advice simulation. Derived advised-student extension of the previously formalized next-level game-selector upper bound, using the uniform next-level honest teacher and the operational advised honest-teacher selector. The source students are uniform; the advice extension and retained additional oracle level are explicit here.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_winning_games_have_next_level_advised_selectors (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hshape : StudentShape P r q f) (hwin : StudentWins P r q f) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x,R x (S x) := by sorry
