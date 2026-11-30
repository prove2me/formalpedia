-- Prove2me | Theorems.hex_37.hex_8f.Thm_StudentTeacher976_Adaptivity_total_search_refutation_encoding
-- name    : StudentTeacher976.Adaptivity.total_search_refutation_encoding
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T22:21:47.700811+00:00
-- url     : https://prove2.me/theorems/378f0b33-a5a9-5149-ab22-2f909e2926a5
-- title:
--   Total verifier search can be encoded into refutations of a trivial relation
-- statement:
--   Let $i\ge0$ and let $T(x,y)$ be a total binary-word search relation whose encoded graph is in $\Delta_{i+1}^p$. Suppose a polynomial $b$ bounds the length of every valid answer. Consider the trivial underlying relation
--
--   $$
--   R_0(x,y)\quad\Longleftrightarrow\quad y=(1),
--   $$
--
--   where $(1)$ is the one-bit word containing a one. There are two faithful refutable presentations $P,Q$ of this same relation. Presentation $P$ has zero-width refutations and tests only whether the candidate equals $(1)$. Presentation $Q$ has refutation width $2b(|x|)$ and has the following property, separately for each of the classes
--
--   $$
--   \mathcal C=\mathrm{FP}^{\Sigma_i^p},
--   \qquad
--   \mathcal C=\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}:
--   $$
--
--   $$
--   \begin{aligned}
--   &\exists F\in\mathcal C\;\forall x:\quad
--    |F(x)|=2b(|x|)\ \wedge\ \neg\varphi_Q(x,\epsilon,F(x))\\
--   &\hspace{25mm}\Longleftrightarrow\quad
--    \exists G\in\mathcal C\;\forall x:\ T(x,G(x)).
--   \end{aligned}
--   $$
--
--   Here $\epsilon$ is the empty candidate word, which is invalid for $R_0$. Thus finding a legal counterexample to this fixed invalid candidate can encode any total verifiable search task, even though the underlying relation always has the same permitted answer. In the advised case one polynomially bounded advice word is shared by all inputs of a given original length. Both equivalences include empty inputs and zero polynomial widths.
--
--   **Formalization Note.** This is a derived encoding within Definitions 1.1–1.2, rather than a separately numbered claim of the source. No hardness of $T$ is assumed. Absence of a selector in either stated class conditionally gives absence of a counterexample finder in that same class; no unconditional search lower bound is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC 2027 submission #976 (October 2026), Definitions 1.1–1.2, pp.6–7, and §3.1 pp.19–21 (the computational role of the chosen counterexample interface), https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf. Derived encoding of total verifier search into the counterexamples of a trivial underlying relation, used in the mission translation/selector criterion.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.total_search_refutation_encoding (i : ℕ) (T : SearchRelation)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,T x y → y.length≤b.eval x.length) :
    ∃ (P Q : RefutablePresentation i (fun (_ : Word) (y : Word) => y=[true])),
      P.refutationLength=0 ∧ (∀ x y z,P.test x y z ↔ y=[true]) ∧ Q.refutationLength=2*b ∧
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,
          (F x).length=Q.refutationLength.eval x.length ∧ ¬ Q.test x [] (F x)) ↔
        ∃ G : Word → Word,InFP i G ∧ ∀ x,T x (G x)) ∧
      ((∃ F : Word → Word,InFPAdvice i F ∧ ∀ x,
          (F x).length=Q.refutationLength.eval x.length ∧ ¬ Q.test x [] (F x)) ↔
        ∃ G : Word → Word,InFPAdvice i G ∧ ∀ x,T x (G x)) := by sorry
