-- Prove2me | Theorems.hex_23.hex_37.Thm_SparseWinLose_theorem_3_general
-- name    : SparseWinLose.theorem_3_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:47:19.43025+00:00
-- url     : https://prove2.me/theorems/23379047-4ac3-5505-8e10-09a043c1c600
-- title:
--   Type one simulation, one-sided form (Theorem 3 with explicit hypotheses)
-- statement:
--   This is Theorem 3 of the source (correctness of the type one single column simulation) with the class hypotheses replaced by the properties its proof actually uses. In this form it applies at every stage of the chain of simulations in the proof of Theorem 6, where the two players' matrices belong to different classes and the game is no longer square.
--
--   Let $A,B$ be real $n\times m$ matrices and $4\le K\le 8$. Assume
--
--   1. every entry of $A$ lies in $\{0,1,2,K\}$;
--   2. every entry of $B$ is $0$ or lies in $[1,8]$, and every row of $B$ has a non-zero entry;
--   3. the columns of $A$ that contain $K$ are exactly its first $k$ columns.
--
--   Let $(A',B')$ be the type one simulation of $(A,B)$ (simulating the first $k$ columns), let $N=\max(n,m)$, let $\varepsilon<1/(240N^2)$, and let $(x^*,y^*)$ be an $\varepsilon$-WSNE of $(A',B')$. Then the translated strategies $x$ and $y$ of the source are well defined (the vectors being re-normalized have positive sum), and
--
--   $$(x,y)\ \text{is a}\ 4005\,N^2\varepsilon\text{-WSNE of}\ (A,B).$$
--
--   The constant $4005$ differs from the source because the source's Lemma 18 contains an arithmetic slip, repaired by a stronger form of Lemma 17 ($S\ge 1/(8N)$). The polynomial dependence on $N$ and $\varepsilon$ is unchanged, and that is all the reduction of Theorem 6 needs.
--
--   **Formalization Note** The simulated matrices, the translation maps and the column order are the platform definitions `TypeOne.simA`, `TypeOne.simB`, `TypeOne.transX`, `TypeOne.transY` and `TypeOne.KColsFirst`.
-- source:
--   The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.1, Theorem 3 (p. 16, PDF 18) and its proof in Appendix D (PDF pp. 31-35)

import Mathlib
import Definitions.hex_0c.hex_83.Def_SparseWinLose_BimatrixEquilibria
import Definitions.hex_f3.hex_d3.Def_SparseWinLose_GameClasses
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose

theorem theorem_3_general : ∀ (n m k : ℕ) (K : ℝ) (A B : Fin n → Fin m → ℝ) (ε : ℝ)
      (xs : Fin (2 * k + n) → ℝ) (ys : Fin (3 * k + (m - k)) → ℝ),
      4 ≤ K → K ≤ 8 → (∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = 2 ∨ A i j = K) →
      (∀ i j, B i j = 0 ∨ (1 ≤ B i j ∧ B i j ≤ 8)) →
      TypeOne.KColsFirst K k A →
      (∀ i, ∃ j, B i j ≠ 0) →
      ε < 1 / (240 * ((max n m : ℕ) : ℝ) ^ 2) →
      IsEpsWSNE ε (TypeOne.simA K k A) (TypeOne.simB k B) xs ys →
      0 < ∑ i, TypeOne.transXpre k xs i ∧ 0 < ∑ j, TypeOne.transYpre ε k ys j ∧
        IsEpsWSNE (4005 * ((max n m : ℕ) : ℝ) ^ 2 * ε) A B (TypeOne.transX k xs)
          (TypeOne.transY ε k ys) := by sorry

end SparseWinLose
