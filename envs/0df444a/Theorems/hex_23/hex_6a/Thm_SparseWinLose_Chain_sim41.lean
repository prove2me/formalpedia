-- Prove2me | Theorems.hex_23.hex_6a.Thm_SparseWinLose_Chain_sim41
-- name    : SparseWinLose.Chain.sim41
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:44:11.070528+00:00
-- url     : https://prove2.me/theorems/236aa37f-c115-59be-9ecb-a3f2304cef84
-- title:
--   Type one simulation ($K=4$) as a reduction: stage 1 to stage 2
-- statement:
--   The type one simulation with $K=4$ turns the row player's matrix from the stage 1 pattern into the stage 2 pattern, and this is a polynomial-time reduction between approximate well-supported equilibrium problems.
--
--   Let $q$ be the column player's side pattern, either $\mathrm{Side}_1$ (Definition 6.1 with non-zero columns) or $\mathrm{Side}_2$ (Definition 6.2 with non-zero columns and at most three $1$s per column), and let $a\ge 1$, $c\ge0$. Then there are $a'\ge1$ and $c'$ such that the following reduces in polynomial time. The source problem is to find a
--
--   $$
--   \varepsilon(N)=\frac{1}{a\,N^{c}}\text{-WSNE}
--   $$
--
--   of an $n\times m$ game $(A,B)$, $N=\max(n,m)$, in which $A$ has the stage 1 pattern with non-zero columns, the columns of $A$ containing $4$ are its first $k$ columns, and $B^{\top}$ has pattern $q$. The target problem is to find a $1/(a'N'^{c'})$-WSNE of a game in which $A$ has the stage 2 pattern with non-zero columns and at most three $1$s in every column ($\mathrm{Side}_2$), and $B^{\top}$ still has pattern $q$.
--
--   The reduction is the type one single column simulation of Section 6.1 with $K=4$, applied to the row player. It formalizes the second step of the proof of Theorem 6, for both possible shapes of the column player's matrix. The extra column condition (at most three $1$s) is recorded because the later type two simulation needs it.
--
--   **Formalization Note** $\mathrm{GameWSNE}$, $\mathrm{Gm}$, $\mathrm{Side}_1$, $\mathrm{Side}_2$ and $\mathrm{epsF}$ are the platform definitions in `Definitions.Def_SparseWinLose_Chain`; the cast `((4 : ℚ) : ℝ)` matches the output class of `SparseWinLose.Chain.sortK` with $K=4$.
-- source:
--   Batziou, Fearnley, Ghosh and Savani, The Complexity of Sparse Win-Lose Bimatrix Games, arXiv:2602.18380v2, Section 6.1 (type one simulation, Theorem 3, Lemmas 6 and 7), pp. 14-16 (PDF 16-18), and proof of Theorem 6, p. 20 (PDF 22)

import Mathlib
import Definitions.hex_c2.hex_67.Def_CardinalMatching_SearchReduces
import Definitions.hex_9f.hex_ba.Def_SparseWinLose_Chain
import Definitions.hex_6c.hex_05.Def_SparseWinLose_TypeOneSim

set_option autoImplicit false

namespace SparseWinLose.Chain

theorem sim41 (q : (n m : ℕ) → (Fin n → Fin m → ℝ) → Prop) (hq : q = Side1 ∨ q = Side2)
    (a c : ℕ) (ha : 0 < a) :
    ∃ a' c' : ℕ, 0 < a' ∧ CardinalMatching.SearchReduces
      (GameWSNE (Gm (fun n m A => Side1 n m A ∧ ∃ k, TypeOne.KColsFirst ((4 : ℚ) : ℝ) k A) q)
        (epsF a c))
      (GameWSNE (Gm Side2 q) (epsF a' c')) := by sorry

end SparseWinLose.Chain
