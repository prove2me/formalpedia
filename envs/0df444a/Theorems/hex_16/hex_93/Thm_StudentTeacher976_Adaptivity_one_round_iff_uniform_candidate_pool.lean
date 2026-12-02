-- Prove2me | Theorems.hex_16.hex_93.Thm_StudentTeacher976_Adaptivity_one_round_iff_uniform_candidate_pool
-- name    : StudentTeacher976.Adaptivity.one_round_iff_uniform_candidate_pool
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T09:43:04.307407+00:00
-- url     : https://prove2.me/theorems/169360d0-6176-5fc0-b181-52804899c3e2
-- title:
--   One-round games are exactly uniform candidate pools containing an answer
-- statement:
--   Fix a hierarchy level $i$, a binary-word relation $R$, and any natural-valued query function $q$. Let $q_*(n)=q(\max\{1,n\})$, including the empty-input resource convention. Then
--
--   $$R\in\mathrm{ST}^{\Sigma_i^p}[1,q]$$
--
--   if and only if $R$ has a faithful refutable presentation at level $i$, and there exist one uniform function $B\in\mathrm{FP}^{\Sigma_i^p}$ and one polynomial $b$ such that, for every input $x$, the output $B(x)$ is the canonical encoding of a list $C_x$ satisfying
--
--   $$|C_x|=q_*(|x|),\qquad
--   \forall y\in C_x\quad |y|\le b(|x|),\qquad
--   \exists y\in C_x\quad R(x,y).$$
--
--   The programs and polynomial are chosen before all inputs. The list need only contain a valid answer: no decider or positive certificate for $R$ is assumed. No separate computability or positivity condition on $q$ is needed. In particular, if the prescribed list size is zero at any input length, neither side holds for all inputs.
--
--   This characterizes the static case of Definition1.2 at the level of underlying relations. The reverse implication works through any faithful presentation of $R$. The result isolates the initial simultaneous-batch quantifiers without exchanging adaptive-history quantifiers.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definition1.2 p7 (independently universal current replies to a simultaneous first batch), Definition1.1 p6 (faithful presentations), and §3.1 p20 (finite simultaneous candidate batches). Derived exact one-round characterization, retaining the source uniform student and original-input resource conventions.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity

theorem StudentTeacher976.Adaptivity.one_round_iff_uniform_candidate_pool (i : ℕ) (R : SearchRelation) (q : ℕ→ℕ) :
    R∈ST i (fun _ => 1) q ↔
      Nonempty (RefutablePresentation i R) ∧
      ∃ B : Word→Word,∃ b : Polynomial ℕ,InFP i B ∧ ∀ x,
        ∃ C : List Word,B x=tup C ∧ C.length=resource q x.length ∧
          (∀ y∈C,y.length ≤ b.eval x.length) ∧ ∃ y∈C,R x y := by sorry
