-- Prove2me | Theorems.hex_34.hex_c2.Thm_StudentTeacher976_Adaptivity_two_round_games_force_superpolynomial_answer_pool_failures
-- name    : StudentTeacher976.Adaptivity.two_round_games_force_superpolynomial_answer_pool_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-02T13:29:42.718166+00:00
-- url     : https://prove2.me/theorems/34c20a1b-3932-5ce7-831f-fcdbe93eea5c
-- title:
--   Two-round games can force superpolynomially many answer-pool failures
-- statement:
--   Fix a hierarchy level $i$ and assume
--
--   $$\Sigma_{i+1}^p\not\subseteq\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   There is one total, polynomially bounded relation $R$, chosen before all candidate generators, such that
--
--   $$R\in\mathrm{ST}^{\Sigma_i^p}[2,1],\qquad
--   \{\langle x,y\rangle:R(x,y)\}\notin\Delta_{i+1}^p/\mathrm{poly}.$$
--
--   Every original-level advised generator of complete finite candidate lists misses all valid answers on superpolynomially many inputs at arbitrarily large lengths. More precisely, for every list-valued $B$ with
--
--   $$x\longmapsto\langle B(x)\rangle\ \in\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly},$$
--
--   and for every polynomial $p\in\mathbb N[X]$ and threshold $N$, there are $n\ge\max\{1,N\}$ and a finite set $V\subseteq\{0,1\}^n$ such that
--
--   $$|V|>p(n),\qquad
--   \forall x\in V\ \forall y\in B(x)\ \neg R(x,y).$$
--
--   This is an absolute lower bound on the number of failed inputs, without asserting any positive fraction of the length-$n$ space. A single fixed program and one polynomially bounded advice word per input length compute the complete pool, so the generator's clock charges every candidate. The winning game covers every raw input, including the empty word.
--
--   The result makes the source's polynomial-residual advice-correction boundary precise for static candidate pools. It is not the main separation for unbounded round functions.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, pinned submission976, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, §3.1 p19 one-coordinate witness-implication relation, pp20–21 polynomial residual U_k and Algorithm1 lines3–4 checking candidates and storing residual witnesses in polynomial advice; Theorem1.4 p7 exact decision hardness. Derived quantitative static-pool obstruction from advised sound witness recognition and the previously formalized polynomial-error correction criterion. Not the full unbounded-round theorem.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.two_round_games_force_superpolynomial_answer_pool_failures (i : ℕ) (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i) :
    ∃ R : SearchRelation,R∈ST i (fun _ => 2) (fun _ => 1) ∧
      {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i ∧
      ∀ B : Word→List Word,InFPAdvice i (fun x => tup (B x)) →
        ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
          0<n ∧ N≤n ∧
          (∀ x∈V,x.length=n ∧ ∀ y∈B x,¬R x y) ∧ p.eval n<V.card := by sorry
