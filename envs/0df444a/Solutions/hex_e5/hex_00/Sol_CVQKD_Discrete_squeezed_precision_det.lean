-- Prove2me | solution 1 for CVQKD.Discrete.squeezed_precision_det
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:22.903573+00:00
-- url     : https://prove2.me/submissions/1692257b-f5a9-4ace-8d77-03ca3d43b09e

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace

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
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem solution {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) {w : ℂ} (hw : ‖w‖ < 1) :
    (1-squeezedThermalCoeffA a b w)*(1-squeezedThermalCoeffB a b w) -
      ‖squeezedThermalCoeffZ a b w‖^2 = squeezedThermalCoeffC a b w := by
  have hg := squeezedThermalGap_pos ha ha' hb hb' hw
  unfold squeezedThermalCoeffA squeezedThermalCoeffB squeezedThermalCoeffZ squeezedThermalCoeffC
  rw [norm_div, norm_mul,div_pow,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,sq_abs,sq_abs]
  field_simp
  unfold squeezedThermalGap
  ring
