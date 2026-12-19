-- Prove2me | solution 1 for CVQKD.Components.actualAliceGivenBob_eq_displacedThermal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:02.415463+00:00
-- url     : https://prove2.me/submissions/f3f02a26-62c1-440a-a767-4a6f525ac678

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_dd.hex_ba.Def_CVQKD_Components_OpticalTotality
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_fb.hex_71.Thm_CVQKD_Components_actualAliceGivenBob_kernel_from_AB
import Theorems.hex_c5.hex_83.Thm_CVQKD_Components_displacedThermalOperator_kernel

noncomputable section

section
/-! Identification of the actual one-copy conditional Alice operator from its
full coherent kernel. The covariance and recorded-correlation conventions are
the existing ones; the Bob record enters physically as conjugate(y). -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
namespace CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

private theorem actualConditional_exponent (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    (((‖y‖ ^ 2 / bobVariance Λ : ℝ) : ℂ) +
      (-((‖packOneCopyAB α (conjugateOneCopyOutcome y)‖ ^ 2 +
          ‖packOneCopyAB β (conjugateOneCopyOutcome y)‖ ^ 2 : ℝ) : ℂ) / 2 +
        ((1 - alicePrecision Λ : ℝ) : ℂ) * conj (α 0) * β 0 +
        ((1 - bobPrecision Λ : ℝ) : ℂ) * y 0 * conj (y 0) +
        precisionCorrelation Λ * conj (α 0) * y 0 +
        conj (precisionCorrelation Λ) * β 0 * conj (y 0))) =
      -((‖α 0‖ ^ 2 + ‖β 0‖ ^ 2 : ℝ) : ℂ) / 2 +
        (conditionalRatio Λ : ℂ) * conj (α 0) * β 0 +
        ((1 - conditionalRatio Λ : ℝ) : ℂ) *
          (conj (α 0) * conditionalDisplacement Λ y + conj (conditionalDisplacement Λ y) * β 0) -
        ((1 - conditionalRatio Λ : ℝ) : ℂ) * ((‖conditionalDisplacement Λ y‖ ^ 2 : ℝ) : ℂ) := by
  rw [conditionalRatio_eq_precision Λ hΛ, conditionalDisplacement_eq_precision Λ hΛ y,
    bobVariance_eq_precision Λ hΛ, oneCopyAlice_norm_sq y]
  simp only [oneCopyAB_norm_sq, packOneCopyAB_zero, packOneCopyAB_one,
    conjugateOneCopyOutcome_apply, Complex.norm_conj]
  simp only [Complex.ofReal_div, Complex.ofReal_add, oneMode_norm_sq_cast,
    map_div₀, map_mul, Complex.conj_ofReal]
  push_cast
  have ha : (alicePrecision Λ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alicePrecision_pos Λ hΛ).ne'
  have hd : (precisionDeterminant Λ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne'
  have he : (precisionDeterminant Λ : ℂ) =
      (alicePrecision Λ : ℂ) * (bobPrecision Λ : ℂ) -
        precisionCorrelation Λ * conj (precisionCorrelation Λ) := by
    rw [← oneMode_norm_sq_cast]
    exact_mod_cast (precisionDeterminant_eq Λ hΛ).symm
  field_simp [ha, hd]
  rw [he]
  ring

/-- The actual conditional Alice kernel, with every off-diagonal argument retained. -/
private theorem actualAliceGivenBob_kernel (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y α β : Outcome 1) :
    inner ℂ (opticalCoherent α) (operator (actualAliceGivenBob Λ y) (opticalCoherent β)) =
      displacedThermalKernel (conditionalRatio Λ) (conditionalDisplacement Λ y) (α 0) (β 0) := by
  rw [actualAliceGivenBob_kernel_from_AB Λ hΛ]
  have hn : ((Real.pi * gaussianDensity 1 (bobVariance Λ) y)⁻¹ : ℂ) =
      (bobVariance Λ : ℂ) * Complex.exp (((‖y‖ ^ 2 / bobVariance Λ : ℝ) : ℂ)) := by
    have h := congrArg Complex.ofReal (bobNormalization_inverse Λ y)
    simpa only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp] using h
  rw [hn, actualABKernel]
  simp only [packOneCopyAB_zero, packOneCopyAB_one, conjugateOneCopyOutcome_apply,
    starRingEnd_self_apply]
  rw [mul_mul_mul_comm, ← Complex.exp_add, actualConditional_exponent Λ hΛ y α β]
  have hc : (bobVariance Λ : ℂ) * (precisionDeterminant Λ : ℂ) =
      ((1 - conditionalRatio Λ : ℝ) : ℂ) := by
    rw [conditionalRatio_eq_precision Λ hΛ, bobVariance_eq_precision Λ hΛ]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (precisionDeterminant_pos Λ hΛ).ne']
    ring
  rw [hc]
  rfl
end CVQKD.Components
end

/-! Identification of the actual one-copy conditional Alice operator from its
full coherent kernel. The covariance and recorded-correlation conventions are
the existing ones; the Bob record enters physically as conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    actualAliceGivenBob Λ y =
      displacedThermalOperator (conditionalRatio Λ) (conditionalDisplacement Λ y) := by
  apply operator_injective
  apply operator_eq_of_opticalKernel_eq
  intro α β
  rw [actualAliceGivenBob_kernel Λ hΛ]
  have h := displacedThermalOperator_kernel (conditionalRatio_nonneg Λ hΛ)
    (conditionalRatio_lt_one Λ hΛ) (conditionalDisplacement Λ y) (α 0) (β 0)
  simpa only [oneModeCoherent, oneModeAmplitude_eq] using h.symm
