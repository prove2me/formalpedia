-- Prove2me | Theorems.hex_36.hex_a4.Thm_FiniteEnergyPlane_tendsto_eLpNorm_residual_rotate_sub_div
-- name    : FiniteEnergyPlane.tendsto_eLpNorm_residual_rotate_sub_div
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T22:03:11.249431+00:00
-- url     : https://prove2.me/theorems/36a489a7-60f8-5120-bf40-8bc888f13bdd
-- title:
--   Cauchy-Riemann residuals of twisted rotation increments of approximate disk solutions converge
-- statement:
--   Let $D$ be the closed unit disk, $k\in\mathbb{Z}$, $1\le p<\infty$, $A$ a $C^1$ map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, $f$ a $C^1$ function on $D$ and $v$ continuous on $D$. Let $w_j$ be $C^1$ on $D$ with $w_j\to v$ uniformly on $D$, and let $\alpha_j\ne0$ with $\alpha_j\to0$. Put
--   $$q_j(z)=\frac{e^{-ik\alpha_j}\,w_j(e^{i\alpha_j}z)-w_j(z)}{\alpha_j}.$$
--   Suppose $\|\partial_sw_j+i\,\partial_tw_j+A\,w_j-f\|_{L^p}/|\alpha_j|\to0$ and $\|q_j\|_{L^p}$ is bounded (norms over the open disk). Then
--   $$\big\|\partial_sq_j+i\,\partial_tq_j+A\,q_j-F\big\|_{L^p}\to0,\qquad F=\Theta f-i(k+1)(f-Av)-(\Theta A)\,v-A(ik\,v),$$
--   where $\Theta g(z)=Dg(z)(iz)$, taken within $D$.
--
--   Role: identifies the right side of the Cauchy–Riemann equation satisfied, in the limit, by the twisted rotation increments of approximate solutions.
--
--   **Formalization Note** $D$ is `closedBall 0 1`, the open disk is `ball 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, $Dw$ is `fderiv ℝ w`, $e^{2\pi it}$ is `ccwLoop 1 t` (so $e^{2\pi ikt}$ is `ccwLoop 1 t ^ k`, a `zpow`), $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and $C^m$ on a set is `ContDiffOn ℝ m`. $e^{i\alpha}$ is `Complex.exp ((α : ℂ) * Complex.I)` and $e^{-ik\alpha}$ is `Complex.exp (-((k : ℂ) * α) * Complex.I)`. $\Theta f(z)$ is `fderivWithin ℝ f (closedBall 0 1) z (Complex.I * z)` and $(\Theta A)(z)$ is `fderivWithin ℝ A (closedBall 0 1) z (Complex.I * z)`; $|\alpha_j|$ enters as `ENNReal.ofReal |α j|`, the bound on $\|q_j\|_{L^p}$ is a constant `B : ℝ≥0`, and $q_j$ is written with a `let`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the regularity up to the boundary)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `k ∈ ℤ`, `1 ≤ p < ∞`, `A` a `C¹` real-linear zeroth-order term and `f` a `C¹` function on the closed unit
disk `D`, and `v` continuous on `D`. Let `w_j` be `C¹` on `D` with `w_j → v` uniformly on `D`, and let
`α_j ≠ 0`, `α_j → 0`. Write `q_j = (e^{-ikα_j} w_j(e^{iα_j} ·) - w_j) / α_j`. Suppose
`‖∂ₛw_j + i ∂ₜw_j + A w_j - f‖_{L^p} / |α_j| → 0` and `‖q_j‖_{L^p}` is bounded (norms on the open disk). Then
`‖∂ₛq_j + i ∂ₜq_j + A q_j - F‖_{L^p} → 0`, where, with `Θg(z) = Dg(z)(iz)` (derivatives within `D`),
`F = Θf - i(k+1)(f - A v) - (ΘA) v - A(ik v)`. -/
theorem tendsto_eLpNorm_residual_rotate_sub_div (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (v : ℂ → ℂ) (hv : ContinuousOn v (closedBall 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ j, ContDiffOn ℝ 1 (w j) (closedBall 0 1))
    (hwv : TendstoUniformlyOn w v atTop (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hres : Tendsto (fun j => eLpNorm
      (fun ζ => ds (w j) ζ + Complex.I * dt (w j) ζ + A ζ (w j ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) / ENNReal.ofReal |α j|) atTop (𝓝 0))
    (B : ℝ≥0) (hB : ∀ j, eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ B) :
    Tendsto (fun j =>
      let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)
      eLpNorm
        (fun ζ => ds q ζ + Complex.I * dt q ζ + A ζ (q ζ) -
          (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
            Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
            fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
            A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
