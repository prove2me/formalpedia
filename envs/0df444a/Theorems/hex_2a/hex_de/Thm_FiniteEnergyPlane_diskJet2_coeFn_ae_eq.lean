-- Prove2me | Theorems.hex_2a.hex_de.Thm_FiniteEnergyPlane_diskJet2_coeFn_ae_eq
-- name    : FiniteEnergyPlane.diskJet2_coeFn_ae_eq
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-10T08:01:14.835451+00:00
-- url     : https://prove2.me/theorems/2ade7ad9-3e17-571b-acc5-8692bcf28be3
-- title:
--   The $L^4$ 2-jet of a map smooth on the closed unit disk is a.e. equal to $(v,Dv,D^2v)$
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk and $V=\mathbb{R}^4$. Let $v:\mathbb{C}\to V$ be smooth on $\bar D$, and let $j(v)=(j_0,j_1,j_2)\in L^4(D)^3$ be its $L^4$ 2-jet (definition `FiniteEnergyPlane_DiskSobolevJets`). Then, almost everywhere on $D$,
--   $$j_0=v,\qquad j_1=Dv,\qquad j_2=D^2v.$$
--
--   Role: identifies the abstract $L^4$ jet of a smooth map with its pointwise derivatives; reusable wherever elements of the jet spaces $W^{2,4}_T$ and $W^{1,4}$ on the disk are compared with smooth maps.
--
--   **Formalization Note** $V$ is `V 1`, the jet is `diskJet2 v`, the measure on $D$ is `diskMeasure`, $\bar D$ is `closedBall 0 1`, and $D^kv$ is `iteratedFDeriv ℝ k v`. The jet is defined with the value $0$ for a component not in $L^4$; the statement says in particular that this case does not occur here.
-- source:
--   Standard

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- For `v` smooth on the closed unit disk, the three components of the `L⁴` 2-jet `diskJet2 v` are
almost everywhere equal on the open disk to `v`, `Dv` and `D²v`. -/
theorem diskJet2_coeFn_ae_eq (v : ℂ → V 1) (hv : ContDiffOn ℝ ∞ v (closedBall 0 1)) :
    ((diskJet2 v).1 : ℂ → V 1) =ᵐ[diskMeasure] v ∧
    ((diskJet2 v).2.1 : ℂ → ℂ [×1]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 v ∧
    ((diskJet2 v).2.2 : ℂ → ℂ [×2]→L[ℝ] V 1) =ᵐ[diskMeasure] iteratedFDeriv ℝ 2 v := by
  sorry

end FiniteEnergyPlane
