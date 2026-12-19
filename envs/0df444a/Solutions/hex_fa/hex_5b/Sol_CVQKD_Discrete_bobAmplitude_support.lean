-- Prove2me | solution 1 for CVQKD.Discrete.bobAmplitude_support
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:19.227199+00:00
-- url     : https://prove2.me/submissions/fbdf67ac-499f-4c07-b9d8-47adf40c58d6

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_98.hex_d1.Def_CVQKD_Components_ClassicalGaussian
import Definitions.hex_e2.hex_b4.Def_CVQKD_Components_CovarianceAlgebra
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_fc.hex_43.Def_CVQKD_Discrete_Gaussian_Amplitude
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_b2.hex_0c.Def_CVQKD_Fock_Separable
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_85.hex_e4.Thm_CVQKD_Components_normalizedFiniteCopyBobVector_eveMarginal
import Theorems.hex_97.hex_8a.Thm_CVQKD_Discrete_amplitude_density
import Theorems.hex_ba.hex_58.Thm_CVQKD_Discrete_marginal_support
import Theorems.hex_67.hex_3c.Thm_CVQKD_Purification_pureEveMarginal_smul

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {n : ℕ} {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef)
  (hn : 0 < n) {R : ℝ} (hR : 0 < R)
include hΛ hn hR

theorem solution {I : Type*} [Countable I] (u : I → CanonicalCopy n) :
    ∀ᵐ y ∂volume, ∀ i, (R • operator (eveMarginal n Λ)) (u i) = 0 →
      ∀ v, inner ℂ (u i) (bobAmplitude n Λ y v) = 0 := by
  let ψ := fun y => normalizedFiniteCopyBobVector n Λ y
  let c := fun y => (Real.sqrt (gaussianDensity n (bobVariance Λ) y) : ℂ)
  have hc (y : Outcome n) : 0 < gaussianDensity n (bobVariance Λ) y :=
    gaussianDensity_strictPositive n (lt_of_lt_of_le zero_lt_one (bobVariance_one_le Λ hΛ)) y
  let B := fun y => amplitude (c y • ψ y)
  have hd (y : Outcome n) : operator (bobDensity n Λ y) = B y ∘L adjoint (B y) := by
    have hc' : ‖c y‖^2 = gaussianDensity n (bobVariance Λ) y := by
      unfold c
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (hc y).le]
    unfold B ψ
    rw [← amplitude_density,pureEveMarginal_smul,hc',normalizedFiniteCopyBobVector_eveMarginal n Λ hΛ,
      bobDensity_eq_density_smul_conditional n hn Λ hΛ]
  have hs := marginal_support B (bobDensity_integrable n hn Λ hΛ)
    (Eventually.of_forall (bobDensity_positive n hn Λ hΛ)) (Eventually.of_forall hd) hR u
  filter_upwards [hs] with y hy
  intro i hi v
  have haz : adjoint (B y) (u i) = 0 := by
    apply ext_inner_right ℂ
    intro w
    rw [adjoint_inner_left,inner_zero_left]
    exact hy i hi w
  have ha : adjoint (bobAmplitude n Λ y) (u i) = 0 := by
    ext d
    have hz := congrArg (fun x : Space (Fin n) => x d) haz
    have hc' : c y ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hc y)).ne'
    simp only [B,amplitude_adjoint,lp.coeFn_smul,Pi.smul_apply,inner_smul_left,
      lp.coeFn_zero,Pi.zero_apply,mul_eq_zero,map_eq_zero,hc',false_or] at hz
    rw [bobAmplitude,amplitude_adjoint]
    exact hz
  rw [← adjoint_inner_left,ha,inner_zero_left]
