-- Prove2me | solution 1 for CVQKD.Discrete.warm_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:22.18652+00:00
-- url     : https://prove2.me/submissions/c2d5138b-ac39-484e-b777-14a90f8eed14

import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Theorems.hex_51.hex_84.Thm_CVQKD_Discrete_precision_residual
import Theorems.hex_e5.hex_00.Thm_CVQKD_Discrete_squeezed_precision_det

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem solution {x : ℝ} (hx : x < 1) :
    0 < warmA Λ x ∧ 0 < warmC Λ x ∧ 1 ≤ warmResidual Λ x ∧
    warmA Λ x * warmB Λ x - ‖warmZ Λ x‖^2 = warmC Λ x ∧
    warmB Λ x + warmA Λ x * ‖drift Λ‖^2 - 2*(conj (drift Λ) * warmZ Λ x).re =
      warmC Λ x * warmResidual Λ x := by
  have hw := unconditionalSqueezing_norm_lt_one Λ hΛ
  have ht := sub_pos.mpr hx
  have a : 0 ≤ warmFirst Λ x := Real.rpow_nonneg (unconditionalFirstRatio_nonneg Λ hΛ) _
  have b : 0 ≤ warmSecond Λ x := Real.rpow_nonneg (unconditionalSecondRatio_nonneg Λ hΛ) _
  have a' : warmFirst Λ x < 1 :=
    Real.rpow_lt_one (unconditionalFirstRatio_nonneg Λ hΛ) (unconditionalFirstRatio_lt_one Λ hΛ) ht
  have b' : warmSecond Λ x < 1 :=
    Real.rpow_lt_one (unconditionalSecondRatio_nonneg Λ hΛ) (unconditionalSecondRatio_lt_one Λ hΛ) ht
  refine ⟨?_,?_, residualVariance_one a a' b' hw _, squeezed_precision_det a a' b b' hw,
    precision_residual a a' b b' hw _⟩
  · have hg := squeezedThermalGap_pos a a' b b' hw
    unfold warmA squeezedThermalCoeffA
    rw [sub_pos, div_lt_iff₀ hg,one_mul]
    unfold squeezedThermalGap
    nlinarith only [a', mul_nonneg (mul_nonneg a (sub_nonneg.mpr b'.le))
      (sq_nonneg ‖unconditionalSqueezing Λ‖)]
  · have hh : 0 < 1-‖unconditionalSqueezing Λ‖^2 := by
      nlinarith [norm_nonneg (unconditionalSqueezing Λ)]
    exact div_pos (mul_pos (mul_pos (sub_pos.mpr a') (sub_pos.mpr b')) hh)
      (squeezedThermalGap_pos a a' b b' hw)
