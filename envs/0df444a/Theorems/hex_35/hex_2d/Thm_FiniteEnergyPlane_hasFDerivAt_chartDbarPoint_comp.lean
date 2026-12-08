-- Prove2me | Theorems.hex_35.hex_2d.Thm_FiniteEnergyPlane_hasFDerivAt_chartDbarPoint_comp
-- name    : FiniteEnergyPlane.hasFDerivAt_chartDbarPoint_comp
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T18:09:52.013439+00:00
-- url     : https://prove2.me/theorems/352da2f2-0e1b-50dd-b5bd-b8ea9fc7fa3d
-- title:
--   The chart jet operator is the derivative of the chart expression along a 2-jet
-- statement:
--   Let $\Phi$, $J$ be as in the chart Cauchy–Riemann operator, and let $w:\mathbb{C}\to\mathbb{R}^4$, $P:\mathbb{C}\to L^1(\mathbb{C};\mathbb{R}^4)$, $Q:\mathbb{C}\to L^2(\mathbb{C};\mathbb{R}^4)$ (multilinear maps) and $z\in\mathbb{C}$ with $Dw(z)=P(z)$ and $DP(z)=Q(z)$ (under the standard curryings), and suppose the pointwise chart expression $G=$ `chartDbarPoint Φ J` is differentiable at $(z,w(z),P(z))$. Then $z'\mapsto G(z',w(z'),P(z'))$ is differentiable at $z$, with derivative the second component of the chart 1-jet at $(z,w(z),P(z),Q(z))$.
--
--   Role: along an actual 2-jet, the 1-jet produced by the chart operator is the derivative of its 0-jet.
--
--   **Formalization Note** The chart 1-jet is `chartDbarJet Φ J z (w z) (P z) (Q z)` and its second component is uncurried with `continuousMultilinearCurryFin1 ℝ ℂ (V 1)`; $Dw(z)=P(z)$ is `HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (P z)) z` and $DP(z)=Q(z)$ is `HasFDerivAt P (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) (Q z)) z`.
-- source:
--   Standard real analysis; used for Hofer, Invent. Math. 114 (1993), Theorem 17

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- The second component of `chartDbarJet` along a 2-jet `(w, P, Q)` with `Dw = P`, `DP = Q`
is the derivative of `z ↦ chartDbarPoint Φ J (z, w z, P z)`. -/
theorem hasFDerivAt_chartDbarPoint_comp (Φ : ℂ × V 1 → V 1) (J : V 1 → V 1 →L[ℝ] V 1)
    (w : ℂ → V 1) (P : ℂ → ℂ [×1]→L[ℝ] V 1) (Q : ℂ → ℂ [×2]→L[ℝ] V 1) (z : ℂ)
    (hw : HasFDerivAt w (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (P z)) z)
    (hP : HasFDerivAt P (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) (V 1) (Q z)) z)
    (hG : DifferentiableAt ℝ (chartDbarPoint Φ J) (z, w z, P z)) :
    HasFDerivAt (fun z' => chartDbarPoint Φ J (z', w z', P z'))
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1) (chartDbarJet Φ J z (w z) (P z) (Q z)).2) z := by
  sorry

end FiniteEnergyPlane
