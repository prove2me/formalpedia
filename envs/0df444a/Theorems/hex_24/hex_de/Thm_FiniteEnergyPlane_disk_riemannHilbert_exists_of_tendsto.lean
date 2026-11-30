-- Prove2me | Theorems.hex_24.hex_de.Thm_FiniteEnergyPlane_disk_riemannHilbert_exists_of_tendsto
-- name    : FiniteEnergyPlane.disk_riemannHilbert_exists_of_tendsto
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-28T10:21:14.621769+00:00
-- url     : https://prove2.me/theorems/24de81a3-1dfc-5ee8-bb78-9f6f7e347c15
-- title:
--   Approximate solutions of the disk boundary value problem with converging interpolation data yield an exact solution
-- statement:
--   Let $D$ be the closed unit disk, $A$ a smooth map from $D$ to the real-linear endomorphisms of $\mathbb{C}$, and $\varphi:\mathbb{R}\to\mathbb{C}\setminus\{0\}$ a smooth $1$-periodic loop of winding number $k\ge0$. Let $z_1,\dots,z_k$ be distinct points of the open disk and $p>2$. All $L^p$ norms below are taken over the open disk. Let $f$ be smooth on $D$, $c_1,\dots,c_k\in\mathbb{C}$ and $r\in\mathbb{R}$. Suppose $w_n:D\to\mathbb{C}$ are smooth with $w_n(e^{2\pi it})\in\mathbb{R}\,\varphi(t)$ for all $t$ and $n$, and
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p}\to0,\qquad w_n(z_j)\to c_j\ (j=1,\dots,k),\qquad w_n(1)\to r\,\varphi(0).$$
--   Then there is a smooth $w:D\to\mathbb{C}$ with
--   $$\partial_sw+i\,\partial_tw+A\,w=f\ \text{ in the interior},\qquad w(e^{2\pi it})\in\mathbb{R}\,\varphi(t)\ \text{ for all } t,$$
--   $$w(z_j)=c_j\quad(j=1,\dots,k),\qquad w(1)=r\,\varphi(0).$$
--
--   Role: the set of data $(f,c,r)$, with $f$ smooth, attained by smooth solutions of the boundary value problem is closed under $L^p$ approximation of the right-hand side together with convergence of the interpolation values.
--
--   **Formalization Note** Smoothness on $D$ is `ContDiffOn` on the closed ball, $\partial_s,\partial_t$ are `ds`, `dt`, the winding number is `HasLoopWind`, the points are an injective `z : Fin k → ℂ` into the open ball, $e^{2\pi it}$ is `ccwLoop 1 t` (so $1$ is `ccwLoop 1 0`), and $L^p$ norms are `eLpNorm` with exponent `ENNReal.ofReal p` for the Lebesgue measure restricted to the open ball.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Let `φ`, `A`, `z₁, …, z_k` and `p > 2` be as for the disk boundary value problem, `f` smooth on
the closed unit disk `D`, `c_j ∈ ℂ` and `r ∈ ℝ`. If smooth `w_n` on `D` with
`w_n(e^{2πit}) ∈ ℝ φ(t)` satisfy `‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0`, `w_n(z_j) → c_j` and
`w_n(1) → r φ(0)`, then there is a smooth solution `w` on `D` of `∂ₛw + i ∂ₜw + A w = f` with
`w(e^{2πit}) ∈ ℝ φ(t)`, `w(z_j) = c_j` and `w(1) = r φ(0)`. -/
theorem disk_riemannHilbert_exists_of_tendsto (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ ∞ A (closedBall 0 1)) (φ : ℝ → ℂ) (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : HasLoopWind φ k) (z : Fin k → ℂ) (hz : Function.Injective z)
    (hzD : ∀ j, z j ∈ ball (0 : ℂ) 1) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ ∞ f (closedBall 0 1)) (c : Fin k → ℂ) (r : ℝ) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) (closedBall 0 1))
    (hbd : ∀ n t, ∃ s : ℝ, w n (ccwLoop 1 t) = s • φ t)
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (hzc : ∀ j, Tendsto (fun n => w n (z j)) atTop (𝓝 (c j)))
    (h1 : Tendsto (fun n => w n (ccwLoop 1 0)) atTop (𝓝 (r • φ 0))) :
    ∃ v : ℂ → ℂ, ContDiffOn ℝ ∞ v (closedBall 0 1) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, ds v ζ + Complex.I * dt v ζ + A ζ (v ζ) = f ζ) ∧
      (∀ t : ℝ, ∃ s : ℝ, v (ccwLoop 1 t) = s • φ t) ∧
      (∀ j, v (z j) = c j) ∧ v (ccwLoop 1 0) = r • φ 0 := by
  sorry

end FiniteEnergyPlane
