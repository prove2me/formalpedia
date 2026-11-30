-- Prove2me | Theorems.hex_0a.hex_87.Thm_StudentTeacher976_Adaptivity_advised_refuters_have_superpolynomial_contract_failures
-- name    : StudentTeacher976.Adaptivity.advised_refuters_have_superpolynomial_contract_failures
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T17:06:46.922422+00:00
-- url     : https://prove2.me/theorems/0a871078-7ccc-56f8-84bc-553f8b15de60
-- title:
--   Hard graph languages force superpolynomially many refuter-contract failures
-- statement:
--   Let $P$ be a faithful refutable presentation of a total search relation $R$ at hierarchy level $i$. Suppose its graph language of encoded input–candidate pairs is not decidable in $\Delta_{i+1}^p/\mathrm{poly}$. Let $\eta(x,y)$ be any refuter computed by a fixed $\mathrm{FP}^{\Sigma_i^p}/\mathrm{poly}$ program on encoded pairs.
--
--   A pair $(x,y)$ satisfies the refuter contract when the returned string has the presentation's exact refutation width and a passing test implies that the same candidate is valid:
--
--   $$|\eta(x,y)|=b(|x|),\qquad \varphi(x,y,\eta(x,y))\Longrightarrow R(x,y).$$
--
--   For every polynomial $p$ and threshold $N$, there is a positive encoded-pair length $n\ge N$ and a finite set $V$ of distinct canonical pair encodings, all of length $n$, such that
--
--   $$|V|>p(n),\qquad\forall\langle x,y\rangle\in V,\quad (x,y)\text{ fails the contract}.$$
--
--   Thus an advised efficient refuter cannot satisfy both legality and honesty outside a polynomial-count exceptional set of encoded pairs. The lengths and counts refer to the whole pair encoding, rather than to the original search input alone. Either width or honesty may fail. The graph-hardness premise is explicit; no game-class separation is asserted.
-- source:
--   Ježil–Tsintsilidas, Parallelism and Adaptivity in Student-Teacher Witnessing, STOC2027 submission #976, October2026, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/976.pdf, Definitions1.1–1.2 pp6–7 exact-width refutations and unrestricted teachers; Section3.1 pp20–21 advice simulation and polynomial-size exceptions. Derived quantitative obstruction: a legal honest refuter decides the underlying relation, and sparse Boolean errors can be repaired by length-uniform polynomial advice. The explicit hardness concerns the encoded graph language.

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)

theorem StudentTeacher976.Adaptivity.advised_refuters_have_superpolynomial_contract_failures (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (hhard : {s | ∃ x y,s=tup [x,y] ∧ R x y}∉DeltaPoly i)
    (refuter : Word → Word → Word)
    (hRefuter : ∃ T : Word → Word,InFPAdvice i T ∧ ∀ x y,T (tup [x,y])=refuter x y) :
    ∀ (p : Polynomial ℕ) (N : ℕ),∃ (n : ℕ) (V : Finset Word),
      0<n ∧ N≤n ∧
      (∀ s∈V,s.length=n ∧ ∃ x y,s=tup [x,y] ∧
        ¬((refuter x y).length=P.refutationLength.eval x.length ∧
          (P.test x y (refuter x y) → R x y))) ∧ p.eval n<V.card := by sorry
