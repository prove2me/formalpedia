-- Prove2me | Theorems.hex_27.hex_99.Thm_BrickworkPorterThomas_Convergence_inverse_moment_of_small_ball
-- name    : BrickworkPorterThomas.Convergence.inverse_moment_of_small_ball
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:49:41.019643+00:00
-- url     : https://prove2.me/theorems/2799db45-c336-5241-a23e-84b0f3d0f82f
-- title:
--   Inverse moment from a small-ball estimate
-- statement:
--   Let $R\ge 0$ be a random variable on a probability space, $d>0$ and $A\ge 0$. If
--
--   $$
--   \Pr\Big[R\le \frac td\Big]\le A\,t^{12/11}\qquad\text{for all }0<t\le 1,
--   $$
--
--   then
--
--   $$
--   \mathbb E\big[R^{-1}\big]\le (1+11A)\,d ,
--   $$
--
--   where $R^{-1}=+\infty$ on $\{R=0\}$. This is the final integration step of Theorem 6.1 of the source, Eqs. (150)–(154): $\mathbb E[R^{-1}]=\int_0^\infty\Pr[R^{-1}>y]\,dy\le d+d\int_0^1 t^{-2}\Pr[dR<t]\,dt$.
-- source:
--   Sen, Hunter-Jones, Local random quantum circuits converge to the Porter-Thomas distribution in polynomial depth, STOC 2027 submission #118, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/118.pdf, Theorem 6.1, Eqs. (150)–(154), p. 21

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist

namespace BrickworkPorterThomas.Convergence

open MeasureTheory

theorem inverse_moment_of_small_ball {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (R : Ω → ℝ) (hR : Measurable R) (hR0 : ∀ ω, 0 ≤ R ω)
    (d A : ℝ) (hd : 0 < d) (hA : 0 ≤ A)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → P {ω | R ω ≤ t / d} ≤ ENNReal.ofReal (A * t ^ (12 / 11 : ℝ))) :
    ∫⁻ ω, (ENNReal.ofReal (R ω))⁻¹ ∂P ≤ ENNReal.ofReal ((1 + 11 * A) * d) := by sorry

end BrickworkPorterThomas.Convergence
