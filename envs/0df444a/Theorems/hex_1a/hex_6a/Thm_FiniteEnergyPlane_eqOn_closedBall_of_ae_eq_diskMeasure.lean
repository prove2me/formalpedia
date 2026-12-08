-- Prove2me | Theorems.hex_1a.hex_6a.Thm_FiniteEnergyPlane_eqOn_closedBall_of_ae_eq_diskMeasure
-- name    : FiniteEnergyPlane.eqOn_closedBall_of_ae_eq_diskMeasure
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-08T16:47:07.282479+00:00
-- url     : https://prove2.me/theorems/1a6acb42-1a8f-5c3a-b1af-14ce1be2f922
-- title:
--   Maps continuous on the closed unit disk and equal almost everywhere on the open disk are equal
-- statement:
--   Let $D\subset\mathbb{C}$ be the open unit disk with Lebesgue measure, $\bar D$ the closed unit disk, and $E$ a real normed space. If $f,g:\mathbb{C}\to E$ are continuous on $\bar D$ and $f=g$ almost everywhere on $D$, then
--   $$f(z)=g(z)\quad\text{for every }z\in\bar D .$$
--
--   Role: an $L^4$ class on the disk has at most one representative continuous on the closed disk, which identifies continuous representatives of Sobolev jets.
--
--   **Formalization Note** The measure on $D$ is `diskMeasure` (Lebesgue measure restricted to `ball 0 1`), and $\bar D$ is `closedBall 0 1`.
-- source:
--   Standard

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Two maps continuous on the closed unit disk `D̄` that agree almost everywhere on the open
unit disk agree everywhere on `D̄`. -/
theorem eqOn_closedBall_of_ae_eq_diskMeasure {E : Type*} [NormedAddCommGroup E] (f g : ℂ → E)
    (hf : ContinuousOn f (closedBall 0 1)) (hg : ContinuousOn g (closedBall 0 1))
    (h : f =ᵐ[diskMeasure] g) : Set.EqOn f g (closedBall 0 1) := by
  sorry

end FiniteEnergyPlane
