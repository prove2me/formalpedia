-- Prove2me | Theorems.hex_42.hex_67.Thm_SparseWinLose_theorem_5_corrected
-- name    : SparseWinLose.theorem_5_corrected
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:55:05.078865+00:00
-- url     : https://prove2.me/theorems/42672d53-0252-5028-a208-f349d7ca43c3
-- title:
--   Type two simulation, corrected (Theorem 5 when every simulated column contains a 2)
-- statement:
--   This is a corrected form of Theorem 5 of the source (correctness of the type two single column simulation). As stated, Theorem 5 is false: a simulated column consisting of four 1s gives a counterexample (see the disproof of `SparseWinLose.theorem_5`). The proof of the source's Lemma 23 uses a row of the encoding block with payoff 1 in both columns $4j+1$ and $4j+2$, and such a row exists exactly when the simulated column contains a $2$. This variant adds that hypothesis and replaces the Stage 3 class hypotheses by the properties the proof uses.
--
--   Let $A,B$ be real $n\times m$ matrices. Assume
--
--   1. every entry of $A$ lies in $\{0,1,2\}$;
--   2. every entry of $B$ is $0$ or lies in $[1,2]$, and every row of $B$ has a non-zero entry;
--   3. the columns of $A$ that are not simple (simple: entries in $\{0,1\}$ and at most three $1$s) are its first $k$ columns;
--   4. each of these first $k$ columns contains an entry equal to $2$.
--
--   Let $(A',B')$ be the type two simulation of $(A,B)$, let $N=\max(n,m)$, let $\varepsilon<1/(200N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of $(A',B')$. Then the translated strategies $x$ and $y$ of the source are well defined (the vectors being re-normalized have positive sum), and
--
--   $$(x,y)\ \text{is a}\ 900\,N^2\varepsilon\text{-WSNE of}\ (A,B).$$
--
--   In the reduction of Theorem 6, hypothesis 4 holds when every column of the Stage 3 game has at most three $1$s, and the games produced by the earlier simulations have this property. So this corrected statement is enough for the final step of the chain.
--
--   **Formalization Note** The simulated matrices, the translation maps and the column order are the platform definitions `TypeTwo.simA`, `TypeTwo.simB`, `TypeTwo.transX`, `TypeTwo.transY` and `TypeTwo.NonSimpleFirst`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.3, Theorem 5 (p. 19, PDF 21) and its proof in Appendix E, Lemmas 21-29 (PDF pp. 35-37); hypothesis 4 repairs the proof of Lemma 23

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_39.hex_1d.Def_SparseWinLose_TypeTwoSim

set_option autoImplicit false

namespace SparseWinLose

theorem theorem_5_corrected : ∀ (n m k : ℕ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (3 * k + n) → ℝ) (ys : Fin (4 * k + (m - k)) → ℝ),
      (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2) →
      (∀ i j, B i j = 0 ∨ (1 ≤ B i j ∧ B i j ≤ 2)) →
      TypeTwo.NonSimpleFirst k A →
      (∀ j : Fin m, j.val < k → ∃ i, A i j = 2) →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (200 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeTwo.simA k A) (TypeTwo.simB k B) xs ys →
      0 < ∑ i, TypeTwo.transXpre k xs i ∧ 0 < ∑ j, TypeTwo.transYpre ε k ys j ∧
        IsEpsWSNE (900 * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeTwo.transX k xs)
          (TypeTwo.transY ε k ys) := by sorry

end SparseWinLose
