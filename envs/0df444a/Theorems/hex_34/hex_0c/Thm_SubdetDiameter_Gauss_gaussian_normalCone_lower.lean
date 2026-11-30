-- Prove2me | Theorems.hex_34.hex_0c.Thm_SubdetDiameter_Gauss_gaussian_normalCone_lower
-- name    : SubdetDiameter.Gauss.gaussian_normalCone_lower
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:35.592155+00:00
-- url     : https://prove2.me/theorems/340cf588-6bb2-4312-b82f-62727549638b
-- title:
--   Gaussian measure of the normal cone of a vertex is at least $(2\pi e)^{-n/2}(n\Delta)^{-n}$
-- statement:
--   Let $A\in\mathbb Z^{m\times n}$ have rows $a_1,\dots,a_m$, let $b\in\mathbb R^m$ and let $P=\{x\in\mathbb R^n : \langle a_i,x\rangle\le b_i\ (i=1,\dots,m)\}$. For $v\in P$ the normal cone is $N_P(v)=\{c : \langle c, y-v\rangle\le 0 \text{ for all } y\in P\}$, the set of objectives maximized over $P$ at $v$. Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Assume every square submatrix of $A$ has determinant at most $\Delta$ in absolute value, let $n\ge1$ and let $v$ be a vertex of $P$. Then
--
--   $$\gamma_n\big(N_P(v)\big)\ \ge\ \frac{1}{(2\pi e)^{n/2}\,(n\Delta)^n}.$$
--
--   This is the Gaussian analogue of the bound $\mathrm{vol}(I_0)\ge 1/(n!\,n^{n/2}\Delta^n)$ on p. 4 of the source: the normal cone contains the image of the cube $[0,1/(n\Delta)]^n$ under the non-singular integer matrix of tight rows, which lies in the ball of radius $\sqrt n$ and has volume at least $(n\Delta)^{-n}$.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 4 (lower bound on vol(I_0))

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem gaussian_normalCone_lower {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℝ)
    (Δ : ℕ) (hΔ : SubdetDiameter.Polytope.SubdetBound A Δ) (hn : 1 ≤ n)
    (v : EuclideanSpace ℝ (Fin n))
    (hv : v ∈ Set.extremePoints ℝ (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b)) :
    ENNReal.ofReal (1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n)) ≤
      stdGaussian (EuclideanSpace ℝ (Fin n))
        (FirstOrderOpt.ConvexTheory.normalCone
          (Hirsch.Hpoly (SubdetDiameter.Polytope.rowVec A) b) v) := by sorry

end SubdetDiameter.Gauss
