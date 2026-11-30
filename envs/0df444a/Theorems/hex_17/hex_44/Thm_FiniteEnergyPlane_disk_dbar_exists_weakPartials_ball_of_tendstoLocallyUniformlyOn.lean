-- Prove2me | Theorems.hex_17.hex_44.Thm_FiniteEnergyPlane_disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn
-- name    : FiniteEnergyPlane.disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-11-29T21:59:46.917253+00:00
-- url     : https://prove2.me/theorems/1744f8e2-2aec-56c0-92d7-dbad7f821508
-- title:
--   Locally uniform limits of approximate solutions of a linear Cauchy-Riemann equation are W^{1,p} weak solutions on smaller disks
-- statement:
--   Let $B$ be the open unit disk, $A$ a continuous map from $B$ to the real-linear endomorphisms of $\mathbb{C}$, $f$ continuous on $B$, and $p>2$. Suppose $w_n:B\to\mathbb{C}$ are $C^1$,
--   $$\big\|\partial_sw_n+i\,\partial_tw_n+A\,w_n-f\big\|_{L^p(B)}\to0,$$
--   and $w_n\to v$ locally uniformly on $B$. Then for every $r<1$ the limit $v$ has weak partial derivatives $v_s,v_t\in L^p(B_r)$ on the disk $B_r=\{|z|<r\}$, and
--   $$v_s+i\,v_t+A\,v=f\quad\text{almost everywhere on }B_r .$$
--
--   Role: locally uniform limits of approximate solutions of the linear Cauchy–Riemann equation with a real-linear zeroth-order term are $W^{1,p}$ weak solutions on every smaller disk; this is the input for regularity results about weak solutions.
--
--   **Formalization Note** The open disk is `ball 0 1` and $B_r$ is `ball 0 r` (for $r\le 0$ it is empty); $\partial_s,\partial_t$ are `ds`, `dt`. The residual norm is `eLpNorm` with exponent `ENNReal.ofReal p` and Lebesgue measure restricted to `ball 0 1`. Weak partial derivatives are `JHolomorphic.HasWeakPartialsOn` (tested against real $C^\infty$ functions with compact support in `ball 0 r`), and $L^p(B_r)$ is `MemLp` for Lebesgue measure restricted to `ball 0 r`. Locally uniform convergence is `TendstoLocallyUniformlyOn` on `ball 0 1`; no boundary condition is assumed.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, Theorems 12 and 15 (ingredient of the solvability statement)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology JHolomorphic
open scoped ContDiff ENNReal NNReal Real

/-- Let `A` be a continuous real-linear zeroth-order term and `f` a continuous function on the
open unit disk, and `p > 2`. If `C¹` maps `w_n` on the open disk satisfy
`‖∂ₛw_n + i ∂ₜw_n + A w_n - f‖_{L^p} → 0` (norm on the open disk) and converge locally uniformly
on the open disk to `v`, then for every `r < 1` the limit `v` has weak partial derivatives
`vₛ, vₜ ∈ L^p` on the disk `|z| < r`, and `vₛ + i vₜ + A v = f` almost everywhere there. -/
theorem disk_dbar_exists_weakPartials_ball_of_tendstoLocallyUniformlyOn (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContinuousOn A (ball 0 1)) (p : ℝ) (hp : 2 < p) (f : ℂ → ℂ)
    (hf : ContinuousOn f (ball 0 1)) (w : ℕ → ℂ → ℂ)
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) (ball 0 1))
    (hres : Tendsto (fun n => eLpNorm
      (fun ζ => ds (w n) ζ + Complex.I * dt (w n) ζ + A ζ (w n ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1))) atTop (𝓝 0))
    (v : ℂ → ℂ) (hv : TendstoLocallyUniformlyOn w v atTop (ball 0 1)) (r : ℝ) (hr : r < 1) :
    ∃ vs vt : ℂ → ℂ, HasWeakPartialsOn (ball 0 r) v vs vt ∧
      MemLp vs (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      MemLp vt (ENNReal.ofReal p) (volume.restrict (ball 0 r)) ∧
      ∀ᵐ ζ ∂(volume.restrict (ball 0 r)), vs ζ + Complex.I * vt ζ + A ζ (v ζ) = f ζ := by
  sorry

end FiniteEnergyPlane
