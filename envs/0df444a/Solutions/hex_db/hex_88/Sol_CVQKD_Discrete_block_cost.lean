-- Prove2me | solution 1 for CVQKD.Discrete.block_cost
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:40.550026+00:00
-- url     : https://prove2.me/submissions/3a1e83f2-356d-4971-8b60-75cf596ab3b5

import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_f6.hex_ec.Def_CVQKD_Discrete_Covariance_Moment
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_da.hex_1e.Def_CVQKD_Discrete_Covariance_Summation
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_6d.hex_ec.Thm_CVQKD_Components_gaussianDensity_record_product
import Theorems.hex_b4.hex_3a.Thm_CVQKD_Discrete_oneCost_nonneg
import Theorems.hex_99.hex_02.Thm_CVQKD_Discrete_product_cost
import Theorems.hex_54.hex_7a.Thm_CVQKD_Discrete_tsum_finite_pairs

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

theorem solution {R : ℝ} (hR : 0 < R) (x : ℝ) (y : Outcome n) :
    ENNReal.ofReal (gaussianDensity n (bobVariance Λ) y) *
      (∑' k, ∑' j, ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ)
        (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ)
        (finiteConditionalColumn n Λ y) k j)) =
      ENNReal.ofReal (R^(-x)) * ∏ i, oneMoment Λ x (recordCopy n y i) := by
  let f (i : Fin n) (k : ℕ × ℕ) (j : ℕ) :=
    ENNReal.ofReal (oneCost Λ x (recordCopy n y i) k j)
  have he (k : Fin n → ℕ × ℕ) (j : Fin n → ℕ) :
      ENNReal.ofReal (columnMoment R x (finiteUnconditionalWeight n Λ)
        (finiteUnconditionalColumn n Λ) (finiteConditionalWeight n Λ)
        (finiteConditionalColumn n Λ y) k j) =
       ENNReal.ofReal (R^(-x)) * ∏ i, f i (k i) (j i) := by
    rw [product_cost hΛ hR, ENNReal.ofReal_mul (Real.rpow_nonneg hR.le _),
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => oneCost_nonneg hΛ _ _ _ _)]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [tsum_finite_pairs n f,gaussianDensity_record_product,
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => (gaussianDensity_strictPositive 1
      (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) _).le), mul_left_comm]
  unfold oneMoment
  rw [Finset.prod_mul_distrib]
