-- Prove2me | Theorems.hex_04.hex_a4.Thm_FrozenGapMacroPeriod_macro_period
-- name    : FrozenGapMacroPeriod.macro_period
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:22:39.957941+00:00
-- url     : https://prove2.me/theorems/04a4464d-aa1d-58d2-b47a-b916785412e4
-- title:
--   Macro period of an equal-clock affine block cycle in a narrow window is at most the number of block types
-- statement:
--   Let $r\ge1$, $A,D$ coprime integers with $D>0$, $b:\{0,\dots,r-1\}\to\mathbb Z$ with pairwise incongruent values modulo $D$, and let $x:\mathbb Z\to\mathbb Z$, $t:\mathbb Z\to\{0,\dots,r-1\}$ satisfy $Dx_{j+1}=Ax_j+b(t_j)$ for all $j$, with $|x_i-x_j|<D$ for all $i,j$, and $t$ periodic. Then equal labels have equal successors ($t_i=t_j\Rightarrow t_{i+1}=t_{j+1}$), and $t$ has a period $q$ with $1\le q\le r$. Proof: if $t_i=t_j$ then $D(x_{i+1}-x_{j+1})=A(x_i-x_j)$, so $D\mid x_i-x_j$ by coprimality, hence $x_i=x_j$ by the window bound; then $D x_{i+1}=Ax_i+b(t_i)$ and the incongruence of the $b$ values force the next labels to agree. Among $t_0,\dots,t_r$ two agree, giving an eventual period at most $r$, which periodicity extends to all indices. This is the macro-period theorem for equal-clock block decompositions of affine cycles (e.g. block decompositions of $3x+1$-type cycles) under a window hypothesis.
-- source:
--   Collatz frozen-gap project (private), macro-period theorem.

import Mathlib

namespace FrozenGapMacroPeriod
theorem macro_period {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (N : ℕ) (hN : 0 < N) (hper : ∀ m : ℤ, t (m + N) = t m) :
    (∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) ∧
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by sorry
end FrozenGapMacroPeriod
