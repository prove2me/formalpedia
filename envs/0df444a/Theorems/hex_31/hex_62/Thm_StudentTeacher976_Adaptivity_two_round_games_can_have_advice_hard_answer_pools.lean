-- Prove2me | Theorems.hex_31.hex_62.Thm_StudentTeacher976_Adaptivity_two_round_games_can_have_advice_hard_answer_pools
-- name    : StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_answer_pools
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:20:50.114968+00:00
-- url     : https://prove2.me/theorems/31624abe-6f38-52f1-bb69-01fb30464b13
-- title:
--   Two-round winning games can have advice-hard answer pools
-- statement:
--   Fix a hierarchy level $i$ and assume
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There exists an underlying total, polynomially bounded search relation $R$ with a uniform two-round, one-query winning game,
--
--   $$R\in\mathrm{ST}^{\Sigma_i^p}[2,1],$$
--
--   whose canonical encoded graph is outside $\Delta_{i+1}^p/\mathrm{poly}$, and for which no original-level advised procedure generates a finite answer pool containing a valid answer on every input. Precisely, there is no list-valued function $B$ such that
--
--   $$x\longmapsto\langle B(x)\rangle\ \in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly},\qquad
--   \forall x\ \exists y\in B(x)\ R(x,y).$$
--
--   The entire encoded pool is output by one fixed, globally clocked oracle machine with one polynomially bounded advice word for each original input length. No externally imposed list-length function is needed: the machine's clock charges its complete output. Empty input and zero witness width are included.
--
--   This is a lower bound on producing static candidate pools even with polynomial advice, for a relation that a uniform student can solve in two rounds. It strengthens the associated teacher-computation obstruction. The main separation for unbounded round functions remains a separate obligation.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7; Theorem1.4 p7 hardness; §3.1 p19 one-coordinate witness-implication relation and p21 Algorithm1 lines3–4 finite witness checking. Derived two-round static-pool hardness under exactly the stated decision assumption. This is not the full unbounded-round separation.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.two_round_games_can_have_advice_hard_answer_pools (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ¬∃ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) ∧
        ∀ x,∃ y∈B x,R x y := by sorry
