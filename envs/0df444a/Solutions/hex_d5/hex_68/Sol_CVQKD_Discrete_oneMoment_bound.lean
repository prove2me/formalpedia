-- Prove2me | solution 1 for CVQKD.Discrete.oneMoment_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:35:51.26077+00:00
-- url     : https://prove2.me/submissions/49ec8da9-bcc7-42cc-8321-329d902f478a

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_b2.hex_02.Def_CVQKD_Components_OpticalRegrouping
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_31.hex_0b.Def_CVQKD_Discrete_Covariance_Warm
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_5f.hex_ac.Def_CVQKD_Discrete_OpticalScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_a2.hex_cf.Thm_CVQKD_Discrete_optical_diagonal
import Theorems.hex_88.hex_03.Thm_CVQKD_Discrete_warm_kernel
import Theorems.hex_7f.hex_49.Thm_CVQKD_Discrete_window_row

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)

private theorem windowFunction_measurable (Λ : ParameterMatrix) (x r : ℝ) (y : Outcome 1) (k : ℕ × ℕ) :
    Measurable (fun z => ENNReal.ofReal (windowFunction Λ x r y k z)) := by
  have hc : Continuous (fun z : ℂ => twoModeCoherent (z,conj (y 0))) := by
    apply continuous_opticalCoherent.comp
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    rintro ⟨i,j⟩
    fin_cases i
    fin_cases j
    · exact continuous_id
    · exact continuous_const
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  unfold windowFunction weightedKernel testWindow opticalScore
  fun_prop

include hΛ in
private theorem windowFunction_sum {r x : ℝ} (hr : 0 < r) (hx : x < 1) (y : Outcome 1) (z : ℂ) :
    ∑' k, ENNReal.ofReal (windowFunction Λ x r y k z) =
    ENNReal.ofReal (windowScale Λ x r *
      Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0))) := by
  have hs := (warm_kernel hΛ hx z y).mul_left
    (windowCoeff Λ x r * testWindow r (conditionalDisplacement Λ y) z)
  have hn (k : ℕ × ℕ) : 0 ≤ windowFunction Λ x r y k z :=
    mul_nonneg (mul_nonneg (windowCoeff_nonneg hΛ x hr) (testWindow_pos _ _ _).le)
      (mul_nonneg (Real.rpow_nonneg (unconditionalWeight_nonneg Λ hΛ k) _) (sq_nonneg _))
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable]
  unfold windowFunction
  rw [hs.tsum_eq,optical_diagonal]
  change ENNReal.ofReal (windowCoeff Λ x r * testWindow r (drift Λ * y 0) z *
    (marginalPower 1 Λ (1-x) * (warmC Λ x *
      Real.exp (opticalExponent (warmA Λ x) (warmB Λ x) (warmZ Λ x) z (y 0))))) = _
  rw [← window_exponent,Real.exp_add,testWindow,windowScale]
  congr 1
  ring
end CVQKD.Discrete
end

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

theorem solution {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1)
    (ht : conditionalRatio Λ ^ x ≤ r) (y : Outcome 1) :
    oneMoment Λ x y ≤ ∫⁻ z : ℂ, ENNReal.ofReal (windowScale Λ x r *
      Real.exp (opticalExponent (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) z (y 0))) := by
  rw [oneMoment,← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum (window_row hΛ hr hr' hx ht y)) ?_
  have h := lintegral_tsum (μ := (volume : Measure ℂ))
    (f := fun k z => ENNReal.ofReal (windowFunction Λ x r y k z))
    (fun k => (windowFunction_measurable Λ x r y k).aemeasurable)
  simp_rw [windowFunction_sum hΛ hr hx] at h
  exact h.ge
