-- Prove2me | solution 1 for CVQKD.Discrete.slice_optical
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:30.316709+00:00
-- url     : https://prove2.me/submissions/cd80249f-8dc0-4fec-abdb-4a27489d60e7

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_9e.hex_3b.Thm_CVQKD_Components_actualABMarginal_squeezedBasis_eigen
import Theorems.hex_35.hex_d4.Thm_CVQKD_Components_oneCopyBobVector_aliceBra
import Theorems.hex_33.hex_42.Thm_CVQKD_Purification_pureHonestMarginal_inner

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

theorem solution (y : Outcome 1) (z : ℂ) (k : ℕ × ℕ) :
    gaussianDensity 1 (bobVariance Λ) y *
      ‖inner ℂ (oneModeCoherent z) (honestSlice Λ y k)‖^2 =
    Real.pi⁻¹ * (unconditionalWeight Λ k)^2 *
      ‖inner ℂ (squeezedColumn Λ k) (twoModeCoherent (z,conj (y 0)))‖^2 := by
  rw [honestSlice, ← inner_eveBra, normalizedOneCopyBobVector, map_smul,
    oneModeCoherent,oneCopyBobVector_aliceBra,retained_twoMode,inner_smul_right,
    norm_mul,mul_pow,bobNormalization_coefficient_sq Λ hΛ]
  have hs : operator (actualABMarginal Λ) (squeezedColumn Λ k) =
      (unconditionalWeight Λ k:ℂ) • squeezedColumn Λ k :=
    actualABMarginal_squeezedBasis_eigen Λ hΛ k
  rw [unconditionalEveColumn,← pureHonestMarginal_inner]
  change _ * (_ * ‖inner ℂ _ (operator (actualABMarginal Λ) (squeezedColumn Λ k))‖^2) = _
  rw [hs,inner_smul_right,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    norm_inner_symm (twoModeCoherent _)]
  have hp := gaussianDensity_strictPositive 1
    (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  field_simp
