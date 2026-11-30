-- Prove2me | Theorems.hex_0a.hex_40.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_subseq_tendsto
-- name    : FiniteEnergyPlane.disk_riemannHilbert_exists_subseq_tendsto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T15:40:33.50199+00:00
-- url     : https://prove2.me/theorems/0a40f275-a1c5-5367-8998-e9797dadd021
-- title:
--   Bounded approximate solutions of the disk boundary value problem have a subsequence converging uniformly to a smooth exact solution
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, $f$ a smooth function on $D$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop with a winding number $k\in\mathbb{Z}$. Let $p>2$; all $L^p$ norms below are taken over the open disk. Suppose $w_n:D\to\mathbb{C}$ are smooth with $w_n(e^{2\pi it})\in\mathbb{R}\,\varphi(t)$ for all $t$ and $n$,
--   $$\sup_n\|w_n\|_{L^p}<\infty\qquad\text{and}\qquad\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p}\to0 .$$
--   Then there are a subsequence $w_{n_i}$ and a smooth $v:D\to\mathbb{C}$ with
--   $$\partial_sv+i\,\partial_tv+A\,v=f\ \text{ in the interior},\qquad v(e^{2\pi it})\in\mathbb{R}\,\varphi(t)\ \text{ for all } t,$$
--   such that $w_{n_i}\to v$ uniformly on $D$ and $\|w_{n_i}-v\|_{L^p}\to0$.
--
--   Role: a compactness statement for the linear Cauchy–Riemann operator with boundary values in a loop of real lines; it is used for the uniform $L^p$ estimate of the boundary value problem and for passing from approximate to exact solutions.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, $\partial_s,\partial_t$ are `ds`, `dt`, the winding number is `HasLoopWind`, $e^{2\pi it}$ is `ccwLoop 1 t`, the $L^p$ bound is a uniform bound `B : ℝ≥0` on `eLpNorm` (exponent `ENNReal.ofReal p`, Lebesgue measure restricted to the open ball), the subsequence is a `StrictMono` index map, and uniform convergence is `TendstoUniformlyOn` on the closed ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ` be a smooth loop in `ℂ \ {0}`, `A` a smooth real-linear zeroth-order term and `f` a
smooth function on the closed unit disk `D`, and `p > 2`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` are bounded in `L^p` and satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0`
(norms on the open disk), then a subsequence converges, uniformly on `D` and in `L^p`, to a smooth
solution `v` on `D` of `∂ₛv + i ∂ₜv + A v = f` with `v(e^{2πit}) ∈ ℝ φ(t)`. -/
theorem disk_riemannHilbert_exists_subseq_tendsto (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℤ)
    (hk : HasLoopWind φ k) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hB : ∃ B : ℝ≥0, ∀ n, eLpNorm (w n) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) ≤ B)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      TendstoUniformlyOn (fun i => w (ψ i)) v atTop (closedBall 0 1) ∧
      Tendsto (fun i => eLpNorm (fun ζ => w (ψ i) ζ - v ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  sorry

end FiniteEnergyPlane
