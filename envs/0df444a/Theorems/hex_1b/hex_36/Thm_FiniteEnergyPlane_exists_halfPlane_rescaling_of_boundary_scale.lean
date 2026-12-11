-- Prove2me | Theorems.hex_1b.hex_36.Thm_FiniteEnergyPlane_exists_halfPlane_rescaling_of_boundary_scale
-- name    : FiniteEnergyPlane.exists_halfPlane_rescaling_of_boundary_scale
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T22:46:04.106997+00:00
-- url     : https://prove2.me/theorems/1b366e8c-ee42-500e-a788-6625f25def9d
-- title:
--   Rescaling a pseudoholomorphic disk at a boundary point of large gradient to the upper half-plane
-- statement:
--   Let $S=H^{-1}(1)\subset\mathbb{R}^4$ be a strictly star-shaped level, $J$ a smooth $d\lambda_0$-compatible complex structure on $\xi$, and $\tilde J$ the induced almost complex structure on the symplectization $\mathbb{R}\times S\cong\mathbb{R}^4\setminus\{0\}$.
--
--   Let $u$ be smooth and nonvanishing on the closed unit disk $\bar D$ and $\tilde J$-holomorphic on $D$. Let $\zeta\in\bar D$ and $R,\varepsilon,D\in\mathbb{R}$ with $0\le D$, $1+D\le R$ and $(1-|\zeta|)R\le D$. Assume $|\nabla u(y)|\le 2R$ for $y\in D$ with $|y-\zeta|\le\varepsilon$, and $R\le 2|\nabla u(p)|$ for some $p\in D$ with $|p-\zeta|R\le 1$.
--
--   Then there are $t\in\mathbb{R}$ and $v:\bar{\mathbb{H}}\to\mathbb{R}^4\setminus\{0\}$ on the closed upper half-plane with
--   1. $v$ smooth on $\bar{\mathbb{H}}$, nonvanishing, $\tilde J$-holomorphic on $\mathbb{H}$;
--   2. $E(v;\mathbb{H})\le E(u;D)$;
--   3. $v(x)=u\big(e^{2\pi i(t+\arctan(x/2R)/\pi)}\big)$ for every real $x$;
--   4. $|\nabla v(z)|\le 2$ for $\operatorname{Im}z>0$, $|z|\le\varepsilon R-D$;
--   5. $|\nabla v(w)|\ge 1/8$ for some $w$ with $\operatorname{Im}w>0$, $|w|\le 2(1+D)$.
--
--   Role: turns a gradient blow-up of disks at bounded distance from the boundary into half-plane data with uniform gradient bounds on growing half-disks, a fixed lower bound near the origin, and an explicit description of the boundary values.
--
--   **Formalization Note** $|\nabla u|$ is `gradNorm H u`, energy is `energy H`, the unit circle is parametrized as `ccwLoop 1`, and items 3 and 5 read `v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π))` and `1 ≤ 8 * gradNorm H v w`.
-- source:
--   H. Hofer, K. Wysocki, E. Zehnder, A characterisation of the tight three-sphere, Duke Math. J. 81 (1995), proof of Theorem 2.1 (case of bounded boundary distance)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Rescaling a pseudoholomorphic disk at a boundary point to the upper half-plane. Let `u` be smooth and
nonvanishing on the closed unit disk and `J̃`-holomorphic inside. Let `ζ` be a point of the closed disk and
`R, ε, D` numbers with `0 ≤ D`, `1 + D ≤ R`, `(1 - |ζ|) R ≤ D`, `|∇u| ≤ 2R` on the open disk within distance
`ε` of `ζ`, and `|∇u(p)| ≥ R/2` at a point `p` of the open disk with `|p - ζ| R ≤ 1`. Then there are `t` and a
map `v` of the closed upper half-plane, smooth, nonvanishing, `J̃`-holomorphic in the open half-plane, with
energy at most that of `u` on the disk, real boundary values `v x = u(e^{2πi(t + arctan(x/2R)/π)})`,
`|∇v| ≤ 2` where `Im z > 0` and `|z| ≤ εR - D`, and `|∇v(w)| ≥ 1/8` at a point `w` with `Im w > 0` and
`|w| ≤ 2(1 + D)`. -/
theorem exists_halfPlane_rescaling_of_boundary_scale (H : V 1 → ℝ) (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J) (u : ℂ → V 1)
    (hu : ContDiffOn ℝ ∞ u (closedBall 0 1)) (hu₀ : ∀ z ∈ closedBall (0 : ℂ) 1, u z ≠ 0)
    (hhol : JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) u)
    (ζ : ℂ) (hζ : ζ ∈ closedBall (0 : ℂ) 1) (R ε D : ℝ) (hD0 : 0 ≤ D) (hRD : 1 + D ≤ R)
    (hD : (1 - ‖ζ‖) * R ≤ D)
    (hloc : ∀ y ∈ ball (0 : ℂ) 1, ‖y - ζ‖ ≤ ε → gradNorm H u y ≤ 2 * R)
    (p : ℂ) (hp : p ∈ ball (0 : ℂ) 1) (hpζ : ‖p - ζ‖ * R ≤ 1) (hpR : R ≤ 2 * gradNorm H u p) :
    ∃ t : ℝ, ∃ v : ℂ → V 1, ContDiffOn ℝ ∞ v {z | 0 ≤ z.im} ∧ (∀ z : ℂ, 0 ≤ z.im → v z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) {z | 0 < z.im} v ∧
      energy H {z | 0 < z.im} v ≤ energy H (ball 0 1) u ∧
      (∀ x : ℝ, v x = u (ccwLoop 1 (t + Real.arctan (x / (2 * R)) / π))) ∧
      (∀ z : ℂ, 0 < z.im → ‖z‖ ≤ ε * R - D → gradNorm H v z ≤ 2) ∧
      ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ 2 * (1 + D) ∧ 1 ≤ 8 * gradNorm H v w := by
  sorry

end FiniteEnergyPlane
