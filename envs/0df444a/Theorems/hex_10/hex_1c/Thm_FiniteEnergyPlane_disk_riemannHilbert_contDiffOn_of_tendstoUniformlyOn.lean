-- Prove2me | Theorems.hex_10.hex_1c.Thm_FiniteEnergyPlane_disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn
-- name    : FiniteEnergyPlane.disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T20:04:12.104274+00:00
-- url     : https://prove2.me/theorems/101ca8b0-ea06-5d61-922d-8c97a8c72910
-- title:
--   Uniform limits of approximate solutions of the disk boundary value problem are smooth exact solutions
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, $f$ a smooth function on $D$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop with a winding number $k\in\mathbb{Z}$. Let $p>2$. Suppose $w_n:D\to\mathbb{C}$ are smooth with $w_n(e^{2\pi it})\in\mathbb{R}\,\varphi(t)$ for all $t$ and $n$,
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p}\to0\quad(\text{norm over the open disk}),$$
--   and $w_n\to v$ uniformly on $D$. Then $v$ is smooth on $D$ and $\partial_sv+i\,\partial_tv+A\,v=f$ in the open disk.
--
--   Role: regularity up to the boundary for the linear Cauchy–Riemann operator with boundary values in a loop of real lines; it turns uniform limits of approximate solutions into exact smooth solutions.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn ℝ ∞` on `closedBall 0 1`, $\partial_s,\partial_t$ are `ds`, `dt`, the winding number is `HasLoopWind`, $e^{2\pi it}$ is `ccwLoop 1 t`, the residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`, and uniform convergence is `TendstoUniformlyOn` on the closed ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}`, `A` a smooth real-linear zeroth-order term and `f` a
smooth function on the closed unit disk `D`, and `p > 2`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk)
and converge uniformly on `D` to `v`, then `v` is smooth on `D` and `∂ₛv + i ∂ₜv + A v = f` in the
open disk. -/
theorem disk_riemannHilbert_contDiffOn_of_tendstoUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoUniformlyOn w v atTop (closedBall 0 1)) :
    ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      ∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ := by
  sorry

end FiniteEnergyPlane
