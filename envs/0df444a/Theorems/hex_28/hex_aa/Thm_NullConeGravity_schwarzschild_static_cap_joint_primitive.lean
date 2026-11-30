-- Prove2me | Theorems.hex_28.hex_aa.Thm_NullConeGravity_schwarzschild_static_cap_joint_primitive
-- name    : NullConeGravity.schwarzschild_static_cap_joint_primitive
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T06:32:53.769488+00:00
-- url     : https://prove2.me/theorems/28aaf0bd-bd3f-5aac-905c-f9066ecb1777
-- title:
--   Fixed-mass Schwarzschild cap-joint primitive
-- statement:
--   Let $M\ge0$, $G_N>0$, and let $a,b>2M$ be exterior radii in a regular angular chart. At each radius write $f(r)=1-2M/r$, $n=f^{-1/2}\partial_T$, and $K=f^{-1}\partial_T+\partial_r$. Put $L(r)=\log(-g(n,K))$, $K_C(r)=r^2/(2G_N)$, and let $\epsilon_C$ denote the orientation factor. The round cap-joint variation is $-\epsilon_C L(r)K_C^{\prime}(r)\,dr$. With $F_M(r)=\tfrac12r^2\log f(r)-Mr-2M^2\log(r-2M)$ one has $F_M^{\prime}(r)=r\log f(r)$. Its scaled primitive gives $\int_a^b -\epsilon_C L(r)K_C^{\prime}(r)\,dr=\frac{\epsilon_C}{2G_N}\bigl(F_M(b)-F_M(a)\bigr)$ for the geometric cap normal and affine generator in Eq. (A.18).
-- source:
--   https://arxiv.org/html/2611.34924v1#A1.E18 Venkatesa Chandrasekaran, arXiv:2611.34924v1, Eq. (A.18). Fixed-mass evaluation for the Schwarzschild exterior in Prove2Me Trial 78 with the published static-cap boost.

import Definitions.hex_b2.hex_49.Def_PhyslibSchwarzschildExteriorCoordinates
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open GeneralRelativity GeneralRelativity.Schwarzschild MeasureTheory Set
open scoped BigOperators

theorem NullConeGravity.schwarzschild_static_cap_joint_primitive (S : SchwarzschildSpacetime) (T θ φ G orientation a b : ℝ)
    (hM : 0 ≤ S.M) (hθ : Real.sin θ ≠ 0) (hG : 0 < G)
    (ha : 2 * S.M < a) (hb : 2 * S.M < b) :
    let f := S.metricFn
    let loc := fun r : ℝ => ![T, r, θ, φ]
    let K := fun r : ℝ => ![(f r)⁻¹, 1, 0, 0]
    let n := fun r : ℝ => ![(Real.sqrt (f r))⁻¹, 0, 0, 0]
    let logBoost := fun r : ℝ =>
      Real.log (-(∑ i, ∑ j, S.toCoordinateMetric.g (loc r) i j * n r i * K r j))
    let charge := fun r : ℝ => r^2 / (2 * G)
    let joint := fun r : ℝ => -orientation * logBoost r * deriv charge r
    let F := fun r : ℝ => r^2 / 2 * Real.log (f r) - S.M * r -
      2 * S.M^2 * Real.log (r - 2 * S.M)
    let primitive := fun r : ℝ => orientation / (2 * G) * F r
    (∀ r > 2 * S.M, HasDerivAt charge (r / G) r ∧
      HasDerivAt F (r * Real.log (f r)) r ∧ HasDerivAt primitive (joint r) r) ∧
    (∫ r in a..b, joint r) = orientation / (2 * G) * (F b - F a) := by sorry
