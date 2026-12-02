-- Prove2me | Theorems.hex_06.hex_0d.Thm_StudentTeacher976_Adaptivity_uniform_optimal_index_local_refuter
-- name    : StudentTeacher976.Adaptivity.uniform_optimal_index_local_refuter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T12:16:43.51487+00:00
-- url     : https://prove2.me/theorems/060dc5ea-33de-5073-8fd3-de60f7d7a5d8
-- title:
--   One uniform next-level refuter defeats every losing input
-- statement:
--   Let $P$ be a faithful refutable presentation of a total search relation $R$ at hierarchy level $i$. Fix polynomial-time unary-length resource functions $r,q$ and one uniform student $f\in\mathrm{FP}^{\Sigma_i^p}$. Assume that every permitted round on every legal preceding history has exactly the prescribed number of candidate positions.
--
--   There is one fixed individual refuter $Z(x,t,j,y)$, computed by one globally clocked program in $\mathrm{FP}^{\Sigma_{i+1}^p}$, with exact reply width and pointwise honesty at every input:
--
--   $$|Z(x,t,j,y)|=c_P(|x|),\qquad
--   P(x,y,Z(x,t,j,y))\ \Longrightarrow\ R(x,y).$$
--
--   It sees only the input, round, query index and that query's candidate. Its actual reply history is formed by simultaneous positionwise responses:
--
--   $$H_Z(x,0)=\varnothing,$$
--
--   $$H_Z(x,t+1)=H_Z(x,t)\mathbin{\frown}
--   \left[\bigl(Z(x,t,j,f(x,t,H_Z(x,t))_j)\bigr)_{j<q(n_*)}\right],
--   \qquad n_*=\max\{1,|x|\}.$$
--
--   For every input $x$, the following are equivalent:
--
--   1. For every complete legal reply history, at least one permitted query passes its corresponding presentation test.
--   2. This fixed refuter's actual run contains a genuine $R$-answer:
--
--   $$\exists t<r(n_*)\ \exists j<q(n_*)\quad
--   R\bigl(x,f(x,t,H_Z(x,t))_j\bigr).$$
--
--   Thus one globally uniform next-level refuter defeats the student simultaneously on every input where its complete-history game loses. Its program, oracle and polynomial clock are chosen before all inputs; the refuter is not selected separately for each input. It receives neither the actual preceding reply history nor other current candidates.
--
--   The result uses only the legal-prefix query-count condition, without adding a full student-shape or candidate-length assumption. Zero resources and the empty input retain their published conventions. The teacher's oracle level remains $i+1$; this does not provide an original-level teacher or presentation translator.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (uniform student, causal simultaneous queries and complete histories), §3.1 p20 (fixing a teacher and its actual execution). Derived uniform adversary proposition: bounded original-level verification permits one-higher-level global search for a losing history, followed by an exact honest individual refuter. The source does not assert original-level computability of this teacher.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.uniform_optimal_index_local_refuter (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length) :
    ∃ (Z : Word→ℕ→ℕ→Word→Word) (T : Word→Word),InFP (i+1) T ∧
      (∀ x t j y,T (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=Z x t j y) ∧
      (∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length ∧
        (P.test x y (Z x t j y) → R x y)) ∧
      ∀ x,
        (∀ H : List (List Word),
          HistoryShape (resource r x.length) (resource q x.length) (P.refutationLength.eval x.length) H →
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j [])) ↔
        (let H : ℕ→List (List Word) := Nat.rec []
          (fun t past => past ++ [(List.range (resource q x.length)).map
            (fun j => Z x t j ((f x t past).getD j []))])
        ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
          R x ((f x t (H t)).getD j [])) := by sorry
