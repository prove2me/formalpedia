-- Prove2me | Theorems.hex_2f.hex_62.Thm_FiniteEnergyPlane_contDiffAt_chartDbarPoint
-- name    : FiniteEnergyPlane.contDiffAt_chartDbarPoint
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:00:21.300984+00:00
-- url     : https://prove2.me/theorems/2f62bbcf-cd2c-56ab-8353-512c30a5632c
-- title:
--   Smoothness of the pointwise chart Cauchy-Riemann expression
-- statement:
--   Let $\Phi:\mathbb{C}\times\mathbb{R}^4\to\mathbb{R}^4$ be $C^\infty$ on an open set $O$, let $J:\mathbb{R}^4\to\mathrm{End}(\mathbb{R}^4)$, and let $q=(z,w,P)$ with $(z,w)\in O$ and $J$ smooth at $\Phi(z,w)$. Then the map $(z,w,P)\mapsto D_z\Phi(z,w)\,1+D_w\Phi(z,w)\,P(1)+J(\Phi(z,w))\big(D_z\Phi(z,w)\,i+D_w\Phi(z,w)\,P(i)\big)$ is $C^\infty$ at $q$.
--
--   Role: the pointwise expression defining the chart Cauchy–Riemann operator is smooth in the jet variables; used to differentiate it along jets.
--
--   **Formalization Note** The map is `chartDbarPoint Φ J` from `FiniteEnergyPlane_DiskSobolevJets` on `ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)`; smoothness is `ContDiffAt ℝ ∞`, and the hypotheses are `ContDiffOn ℝ ∞ Φ O` with `IsOpen O`, and `ContDiffAt ℝ ∞ J (Φ (q.1, q.2.1))`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `chartDbarPoint Φ J` is smooth at `q` when `Φ` is smooth on an open set containing
`(q.1, q.2.1)` and `J` is smooth at `Φ (q.1, q.2.1)`. -/
theorem contDiffAt_chartDbarPoint (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    {O : Set (ℂ × V 1)} (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (q : ℂ × V 1 × (ℂ [×1]→L[ℝ] V 1)) (hq : (q.1, q.2.1) ∈ O)
    (hJ : ContDiffAt ℝ ∞ J (Φ (q.1, q.2.1))) : ContDiffAt ℝ ∞ (chartDbarPoint Φ J) q := by
  sorry

end FiniteEnergyPlane
