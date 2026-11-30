-- Prove2me | Theorems.hex_26.hex_2a.Thm_ListReplicableBias_LowerBound_discrete_neighborhood_sperner
-- name    : ListReplicableBias.LowerBound.discrete_neighborhood_sperner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T21:00:25.874532+00:00
-- url     : https://prove2.me/theorems/262a5873-facf-4eff-acff-169e3d6c94f3
-- title:
--   Discrete neighborhood Sperner/KKM lemma on the grid $\{0,\dots,n\}^d$
-- statement:
--   Let $d,n,m\in\mathbb N$ and let $G_n=\{0,1,\dots,n\}^d\subseteq\mathbb Z^d$ be the integer grid. Let $\chi:\mathbb Z^d\to C$ be an arbitrary coloring with an arbitrary color set $C$ which is a **Sperner/KKM coloring of the grid**: no two grid points $x,y\in G_n$ with $x_i=0$ and $y_i=n$ for some coordinate $i$ receive the same color.
--
--   Then there is a grid point $P\in G_n$ and a finite set $T\subseteq G_n$ of grid points with pairwise distinct colors, all within sup-distance $m$ of $P$ (that is, $|y_i-P_i|\le m$ for all $y\in T$ and all $i$), such that
--
--   $$
--   |T|\;\ge\;\left(\frac{n+2m}{n+m}\right)^{d},\qquad\text{stated as}\qquad (n+2m)^d\le |T|\,(n+m)^d .
--   $$
--
--   This is the grid version of the Neighborhood Sperner/KKM lemma of Vander Woude, Dixon, Pavan, Radcliffe and Vinodchandran. Rescaling the grid to a cube $[a,b]^d$ with mesh $(b-a)/n$ and letting $m/n$ approach $r/(b-a)$ yields Theorem 5.2 of the source, so this purely combinatorial statement carries the geometric content of that theorem without any measurability assumption on the coloring.
--
--   **Formalization Note** The ratio is stated multiplicatively to avoid division; the color set is arbitrary and distinctness is witnessed by injectivity of $\chi$ on $T$.
-- source:
--   Vander Woude, Dixon, Pavan, Radcliffe, Vinodchandran, Replicability in Learning: Geometric Partitions and KKM-Sperner Lemma, NeurIPS 2024, https://proceedings.neurips.cc/paper_files/paper/2024/hash/8ff87c96935244b63503f542472462b3-Abstract-Conference.html, Appendix A.4, proof of Theorem A.15 (Subclaims A.16–A.19), discretized; used for Theorem 5.2 of Chen–Bastan–Pavan–Vinodchandran, The Price of List Replicability: Tight Bounds for Bias Estimation, STOC 2027 submission #681, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/681.pdf, PDF p. 4

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ListReplicableBias.LowerBound

/-- Grid form of the Neighborhood Sperner/KKM lemma: a discretization of the
proof of [VWDP+24, Theorem A.15] (extension by clamping, one orthant shift per
color, coordinatewise expansion count, pigeonhole). -/
theorem discrete_neighborhood_sperner {d : ℕ} {C : Type*} (n m : ℕ)
    (χ : (Fin d → ℤ) → C)
    (hχ : ∀ x y : Fin d → ℤ, (∀ i, 0 ≤ x i ∧ x i ≤ n) → (∀ i, 0 ≤ y i ∧ y i ≤ n) →
      ∀ i, x i = 0 → y i = n → χ x ≠ χ y) :
    ∃ P : Fin d → ℤ, (∀ i, 0 ≤ P i ∧ P i ≤ n) ∧ ∃ T : Finset (Fin d → ℤ),
      (∀ y ∈ T, ∀ i, 0 ≤ y i ∧ y i ≤ n ∧ |y i - P i| ≤ m) ∧
      Set.InjOn χ (T : Set (Fin d → ℤ)) ∧
      ((n : ℝ) + 2 * m) ^ d ≤ (T.card : ℝ) * ((n : ℝ) + m) ^ d := by sorry

end ListReplicableBias.LowerBound
