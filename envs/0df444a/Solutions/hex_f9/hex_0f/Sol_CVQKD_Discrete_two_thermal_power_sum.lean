-- Prove2me | solution 1 for CVQKD.Discrete.two_thermal_power_sum
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:32.190674+00:00
-- url     : https://prove2.me/submissions/18c1b985-8ed8-49b6-a1b5-b8f4e643a715

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution {r s z : ℝ} (h0 : 0 ≤ r) (h1 : r < 1)
    (h2 : 0 ≤ s) (h3 : s < 1) (hz : 0 < z) :
    HasSum (fun k => twoModeThermalWeight r s k ^ z) (thermalPower r z * thermalPower s z) := by
  have hr := thermal_power_sum h0 h1 hz
  have hs := thermal_power_sum h2 h3 hz
  have hp := hr.mul hs (hr.summable.mul_of_nonneg hs.summable
    (fun k => Real.rpow_nonneg (thermalWeight_nonneg h0 h1 k) _)
    (fun k => Real.rpow_nonneg (thermalWeight_nonneg h2 h3 k) _))
  simp_rw [twoModeThermalWeight_eq,Real.mul_rpow (thermalWeight_nonneg h0 h1 _)
    (thermalWeight_nonneg h2 h3 _)]
  exact hp
