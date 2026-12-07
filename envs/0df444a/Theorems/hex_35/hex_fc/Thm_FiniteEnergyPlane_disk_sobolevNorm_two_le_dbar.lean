-- Prove2me | Theorems.hex_35.hex_fc.Thm_FiniteEnergyPlane_disk_sobolevNorm_two_le_dbar
-- name    : FiniteEnergyPlane.disk_sobolevNorm_two_le_dbar
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-05T22:01:30.627201+00:00
-- url     : https://prove2.me/theorems/35fc8b42-9065-5da9-8462-ab2511f146df
-- title:
--   W^{2,p} estimate for the Cauchy-Riemann operator on the disk with a real boundary condition
-- statement:
--   Let $D$ be the open unit disk, $c\in\mathbb{C}\setminus\{0\}$, $k\in\mathbb{Z}$ and $1<p<\infty$. Then there is a constant $C\ge0$ such that every $w:\mathbb{C}\to\mathbb{C}$ smooth on $\bar D$ with the boundary condition
--   $$w(e^{2\pi it})\in\mathbb{R}\,c\,e^{2\pi ikt}\quad\text{for all }t\in\mathbb{R}$$
--   satisfies
--   $$\|w\|_{W^{2,p}(D)}\le C\big(\|\partial_sw+i\,\partial_tw\|_{W^{1,p}(D)}+\|w\|_{L^p(D)}\big).$$
--
--   Role: the $W^{2,p}$ a priori estimate up to the boundary for the Cauchy–Riemann operator with a totally real boundary condition on the disk; the second-order companion of `FiniteEnergyPlane.disk_riemannHilbert_estimate`.
--
--   **Formalization Note** $\|\varphi\|_{W^{k,p}(D)}$ is `DbarRegularity.sobolevNorm k p (ball 0 1) φ` (the sum over $j\le k$ of the $L^p(D)$ norms of `iteratedFDeriv ℝ j φ`), $\|w\|_{L^p(D)}$ is `eLpNorm w p (volume.restrict (ball 0 1))`, $p$ is in `ℝ≥0∞`, $\partial_sw$ and $\partial_tw$ are `ds w`, `dt w`, and $e^{2\pi it}$ is `ccwLoop 1 t`; the boundary condition reads `∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3 (elliptic estimates for the Riemann–Hilbert problem on the disk)

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- The `W^{2,p}` estimate up to the boundary for the Cauchy–Riemann operator on the unit disk `D` with a
real boundary condition of winding type `k`, `1 < p < ∞`. Let `c ≠ 0` and `k ∈ ℤ`. There is a constant
`C` such that every `w` smooth on the closed unit disk with `w(e^{2πit}) ∈ ℝ c e^{2πikt}` satisfies
`‖w‖_{W^{2,p}(D)} ≤ C (‖∂ₛw + i ∂ₜw‖_{W^{1,p}(D)} + ‖w‖_{L^p(D)})`. -/
theorem disk_sobolevNorm_two_le_dbar (c : ℂ) (hc : c ≠ 0) (k : ℤ) (p : ℝ≥0∞) (hp : 1 < p)
    (hp' : p < ⊤) :
    ∃ C : ℝ≥0, ∀ w : ℂ → ℂ, ContDiffOn ℝ ∞ w (closedBall 0 1) →
      (∀ t : ℝ, ∃ s : ℝ, w (ccwLoop 1 t) = s • (c * ccwLoop 1 t ^ k)) →
      DbarRegularity.sobolevNorm 2 p (ball 0 1) w ≤
        C * (DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => ds w z + Complex.I * dt w z) +
          eLpNorm w p (volume.restrict (ball 0 1))) := by
  sorry

end FiniteEnergyPlane
