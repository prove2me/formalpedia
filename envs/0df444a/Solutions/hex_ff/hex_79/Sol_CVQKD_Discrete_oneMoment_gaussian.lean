-- Prove2me | solution 1 for CVQKD.Discrete.oneMoment_gaussian
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:38:34.611935+00:00
-- url     : https://prove2.me/submissions/88674359-7378-485b-8655-fc6b7ffdb979

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_7c.hex_0e.Def_CVQKD_Discrete_Covariance_Window
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_86.hex_2e.Thm_CVQKD_Discrete_marginal_power_sum
import Theorems.hex_d5.hex_68.Thm_CVQKD_Discrete_oneMoment_bound
import Theorems.hex_a8.hex_c1.Thm_CVQKD_Discrete_optical_laplace
import Theorems.hex_d4.hex_02.Thm_CVQKD_Discrete_warm_facts
import Theorems.hex_b0.hex_d9.Thm_CVQKD_Discrete_window_facts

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

include hΛ
private theorem window_reduce {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) :
    covarianceMoment Λ x r = jointMoment Λ x r := by
  obtain ⟨_,hc,hw,_⟩ := warm_facts hΛ hx
  obtain ⟨_,_,hd⟩ := window_facts hΛ hr hr' hx
  have he : 1 + (r⁻¹-1)*warmResidual Λ x = (r+(1-r)*warmResidual Λ x) / r := by
    field_simp
  rw [covarianceMoment, jointMoment,hd,he]
  have hpos : 0 < r+(1-r)*warmResidual Λ x :=
    add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.mpr hr') (zero_le_one.trans hw))
  field_simp

private theorem windowScale_nonneg {r x : ℝ} (hr : 0 < r) (hx : x < 1) :
    0 ≤ windowScale Λ x r := by
  have hm : 0 ≤ marginalPower 1 Λ (1-x) :=
    (marginal_power_sum hΛ 1 (sub_pos.mpr hx)).nonneg
      (fun i => Real.rpow_nonneg (finiteUnconditionalWeight_nonneg 1 Λ hΛ i) _)
  exact mul_nonneg (div_nonneg (windowCoeff_nonneg hΛ x hr) Real.pi_pos.le)
    (mul_nonneg hm (warm_facts hΛ hx).2.1.le)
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
    oneMoment Λ x y ≤ ENNReal.ofReal (jointMoment Λ x r) *
      ENNReal.ofReal (gaussianDensity 1 (windowVar Λ x r) y) := by
  obtain ⟨ha,hb,_⟩ := window_facts hΛ hr hr' hx
  refine le_trans (oneMoment_bound hΛ hr hr' hx ht y) ?_
  rw [optical_laplace ha _ (windowScale_nonneg hΛ hr hx) hb (y 0),
    ← window_reduce hΛ hr hr' hx,covarianceMoment_eq,gaussianDensity_eq_prod,
    Fintype.prod_unique]
  have hg := (gaussianDensity_strictPositive 1 (inv_pos.mpr hb) y).le
  rw [gaussianDensity_eq_prod,Fintype.prod_unique, show (default : Fin 1) = 0 from rfl] at hg
  rw [mul_comm _ (scalarGaussianDensity _ _),ENNReal.ofReal_mul hg,mul_comm]
  exact le_rfl
