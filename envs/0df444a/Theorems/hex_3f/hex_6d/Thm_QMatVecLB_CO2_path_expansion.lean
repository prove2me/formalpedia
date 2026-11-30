-- Prove2me | Theorems.hex_3f.hex_6d.Thm_QMatVecLB_CO2_path_expansion
-- name    : QMatVecLB.CO2.path_expansion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:51.07316+00:00
-- url     : https://prove2.me/theorems/3f6da306-efd2-5c67-987a-c92c3beeaa4b
-- title:
--   Outcome statistics of query algorithms as trigonometric sums
-- statement:
--   Let $\mathcal A$ be a quantum query algorithm making $t$ queries to the function oracle $|x,y\rangle\mapsto e^{2\pi i\,y f(x)}|x,y\rangle$ on the grid (identity outside the unit ball), run on the hard instance $f_A(x)=\frac{\alpha}{2}\|A^{\mathsf T}x\|^2+\beta x_0$. Let $P_A(z)$ be the probability of outcome $z$, let $r\ge0$, and let $g$ be any real function of $r$ outcomes. Then there are a finite index set $I$, complex coefficients $c_i$, points $x_{i,1},\dots,x_{i,2tr}\in\mathbb R^n$ and reals $y_{i,j}$, all independent of $A$, such that for every $A$
--   $$\sum_{z_1,\dots,z_r}\Big(\prod_{l=1}^r P_A(z_l)\Big)g(z_1,\dots,z_r)=\sum_{i\in I}c_i\exp\Big(2\pi i\sum_{j=1}^{2tr}y_{i,j}f_A(x_{i,j})\Big).$$
--
--   This is the path expansion behind Lemma 3.1: each term depends on $A$ only through the $2tr$ vectors $A^{\mathsf T}x_{i,j}$.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 3.1 (Fourier support of query-algorithm acceptance probabilities on rank <= 2t)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem path_expansion {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) (r : ℕ) (g : (Fin r → FunQuery n k × W) → ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℂ) (pts : ι → Fin (2 * t * r) → RVec n)
      (ys : ι → Fin (2 * t * r) → ℝ),
      ∀ A : RMat n,
        (((∑ z : Fin r → FunQuery n k × W, (∏ l, outProb alg A (z l)) * g z : ℝ)) : ℂ) =
          ∑ i, c i * phaseExp (∑ j, ys i j * hardF (hardAlpha n) (hardBeta n) A (pts i j)) := by sorry

end QMatVecLB.CO2
