-- Prove2me | Theorems.hex_22.hex_ab.Thm_SparseWinLose_Chain_sim81
-- name    : SparseWinLose.Chain.sim81
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:32:03.661304+00:00
-- url     : https://prove2.me/theorems/22ab6f2b-c729-59ac-9fe5-28101a44160e
-- title:
--   Type one simulation ($K=8$) as a reduction: Definition 5.2 to stage 1
-- statement:
--   The type one simulation with $K=8$ turns the row player's matrix from the pattern of Definition 5.2 into the pattern of a stage 1 game, and this is a polynomial-time reduction between approximate well-supported equilibrium problems.
--
--   Let $q$ be the column player's side pattern, either $\mathrm{Side}_0$ (Definition 5.2) or $\mathrm{Side}_1$ (Definition 6.1 together with non-zero columns), and let $a\ge 1$, $c\ge 0$. Then there are $a'\ge 1$ and $c'$ such that finding a
--
--   $$
--   \varepsilon(N)=\frac{1}{a\,N^{c}}\text{-WSNE}
--   $$
--
--   of an $n\times m$ game $(A,B)$, $N=\max(n,m)$, with $A$ of the Definition 5.2 pattern, the columns of $A$ containing $8$ being its first $k$ columns, and $B^{\top}$ of pattern $q$, reduces in polynomial time to finding a $1/(a' N'^{c'})$-WSNE of a game in which $A$ follows the stage 1 pattern with non-zero columns (Side 1) and $B^{\top}$ still follows $q$.
--
--   The reduction maps $(A,B)$ to the type one single column simulation $(A',B')$ of Section 6.1 and maps an equilibrium back by the paper's "Translating back" rule. It formalizes the first step of the proof of Theorem 6, applied to the row player, for both possible shapes of the column player's matrix.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$, $\mathrm{Side}_0$, $\mathrm{Side}_1$ and $\mathrm{epsF}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; the cast `((8 : ℚ) : ℝ)` matches the output class of `SparseWinLose.Chain.sortK` with $K=8$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.1 (type one simulation, Theorem 3, Lemmas 5 and 6), pp. 14-16 (PDF 16-18), and proof of Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem sim81 (q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (hq : q = Side0 ∨ q = Side1)
    (a c : ℕ) (ha : 0 < a) :
    ∃ a' c' : ℕ, 0 < a' ∧ CardinalMatching.SearchReduces
      (GameWSNE (Gm (fun n m A => Side0 n m A ∧ ∃ k, TypeOne.KColsFirst ((8 : ℚ) : ℝ) k A) q)
        (epsF a c))
      (GameWSNE (Gm Side1 q) (epsF a' c')) := by sorry

end SparseWinLose.Chain
