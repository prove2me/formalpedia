-- Prove2me | Theorems.hex_17.hex_7f.Thm_DiazModulus_dalag_prop_12_4
-- name    : DiazModulus.dalag_prop_12_4
-- status  : Proved
-- author  : @carlok
-- created : 2026-11-30T06:47:00.59961+00:00
-- url     : https://prove2.me/theorems/177fd9d4-a887-556c-90ef-a7f2d9467878
-- title:
--   Waldschmidt 2000 (DALAG), Prop. 12.4 (D. Roy): for k-free x₁, …, xₙ, every matrix over kx₁ + ⋯ + kxₙ is k-equivalent to a block matrix graded by the spans kx₁ + ⋯ + kx_m
-- statement:
--   Let $k$ and $K$ be fields with $K$ a $k$-algebra (for example $k \subseteq K$). For $y_1, \dots, y_m \in K$ write $\mathcal E_j = k y_1 + \dots + k y_j$ ($0 \le j \le m$, so $\mathcal E_0 = \{0\}$). $N$ is *$k$-equivalent* to $M$ if $N = PMQ$ for invertible matrices $P \in \mathrm{GL}_s(k)$, $Q \in \mathrm{GL}_t(k)$, read in $K$. An $s \times t$ matrix $N$ with entries in $K$ is *in the block form of Prop. 12.4 for $y_1, \dots, y_m$* if there is a non-decreasing function $\beta$ from $\{0, 1, 2, \dots\}$ to $\{0, 1, \dots, m\}$, with $\beta(p) < m$ only when $p < s$ and $p < t$, such that, rows and columns of $N$ being numbered from $0$: every diagonal entry $N_{pp}$ with $\beta(p) < m$ lies in $\mathcal E_{m - \beta(p)}$ and not in $\mathcal E_{m - \beta(p) - 1}$; and every other entry $N_{pq}$ lies in $\mathcal E_{\max(m - 1 - \min(\beta(p), \beta(q)),\, 0)}$.
--
--   Here $\beta(p)$ is the $0$-based index of the block that contains row $p$ and column $p$. The indices $p$ with $\beta(p) = i - 1$ ($1 \le i \le m$) form the $i$-th square block $N_{ii}$, of size $r_i \ge 0$, with the same cut points on rows and columns; the remaining rows and columns form block $m + 1$. So $N$ is the block matrix $(N_{ij})_{1 \le i, j \le m + 1}$ of DALAG Prop. 12.4: the diagonal entries of $N_{ii}$ ($i \le m$) lie in $\mathcal E_{m-i+1}$ and not in $\mathcal E_{m-i}$, its other entries lie in $\mathcal E_{m-i}$, the entries of $N_{ij}$ and $N_{ji}$ ($i < j \le m + 1$) lie in $\mathcal E_{m-i}$, and $N_{m+1,m+1} = 0$ (both levels are $m$, and $\mathcal E_0 = \{0\}$). The second clause alone gives the off-diagonal entries of the square blocks, the off-diagonal blocks and the zero block.
--
--   Let $x_1, \dots, x_n \in K$ be linearly independent over $k$. Then every $s \times t$ matrix $M$ with entries in $kx_1 + \dots + kx_n$ is $k$-equivalent to a matrix in the block form of Prop. 12.4 for $x_1, \dots, x_n$.
-- source:
--   M. Waldschmidt, Diophantine Approximation on Linear Algebraic Groups, Grundlehren der mathematischen Wissenschaften 326, Springer, 2000, Prop. 12.4 (p. 422), as printed; DALAG introduces it as the more general result that the inductive proof of Prop. 12.2 yields, where the xᵢ are not assumed algebraically independent, citing D. Roy (1989), Lemme. The block form is written through a level function β, the 0-based index of the block of each row and column; one clause, with subtraction truncated at 0, covers the off-diagonal entries of the square blocks, the off-diagonal blocks and the zero block. The printed hypothesis that x₁, …, xₙ are linearly independent over k is kept: the printed proof uses it (xₙ₊₁ ∉ kx₁ + ⋯ + kxₙ in the induction step), although the statement also holds without it: skip a level when xₙ₊₁ lies in the span of the others (checked by hand, not formalised). The proof is the printed induction on n; for n = 0 the matrix is 0. Proved from DiazModulus.dalag_prop_12_4_step. Formal proof: Diaz modulus mission, 29 November 2026 (C. Perassi).

import Definitions.hex_38.hex_06.Def_DiazModulus

open Complex ComplexConjugate

namespace DiazModulus

theorem dalag_prop_12_4 {k K : Type*} [Field k] [Field K] [Algebra k K] {n : ℕ} (x : Fin n → K)
    (hx : LinearIndependent k x) {s t : ℕ} (M : Matrix (Fin s) (Fin t) K)
    (hM : ∀ i j, M i j ∈ Submodule.span k (Set.range x)) :
    ∃ (β : ℕ → ℕ) (P : Matrix (Fin s) (Fin s) k) (Q : Matrix (Fin t) (Fin t) k),
      Monotone β ∧ (∀ p, β p ≤ n) ∧ (∀ p, β p < n → p < s ∧ p < t) ∧
      IsUnit P.det ∧ IsUnit Q.det ∧
      ∀ (i : Fin s) (j : Fin t),
        (i.val = j.val → β i.val < n →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n - β i.val}) ∧
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∉
            Submodule.span k (x '' {l | l.val < n - β i.val - 1})) ∧
        (¬ (i.val = j.val ∧ β i.val < n) →
          (P.map (algebraMap k K) * M * Q.map (algebraMap k K)) i j ∈
            Submodule.span k (x '' {l | l.val < n - 1 - min (β i.val) (β j.val)})) := by
  sorry

end DiazModulus
