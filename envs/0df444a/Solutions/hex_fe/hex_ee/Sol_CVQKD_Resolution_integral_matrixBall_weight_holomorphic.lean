-- Prove2me | solution 1 for CVQKD.Resolution.integral_matrixBall_weight_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:15:54.15543+00:00
-- url     : https://prove2.me/submissions/1bd9c3f6-a661-4879-be37-cfb473a97b85

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_4e.hex_2b.Def_CVQKD_Resolution_CircularMean
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors
import Theorems.hex_e1.hex_07.Thm_CVQKD_Resolution_matrixBall_phase_iff
import Theorems.hex_97.hex_52.Thm_CVQKD_Resolution_matrixBall_smul_mem
import Theorems.hex_f7.hex_85.Thm_CVQKD_Resolution_normalizingDeterminant_phase
import Theorems.hex_db.hex_e0.Thm_CVQKD_Resolution_parameterMatrix_phase_measurePreserving

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
namespace CVQKD.Resolution
open CVQKD.Fock

private theorem integral_matrixBall_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A in matrixBall, f (z • A)) = ∫ A in matrixBall, f A := by
  have h := (parameterMatrix_phase_measurePreserving z hz).setIntegral_preimage_emb
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding f matrixBall
  have he : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
    ext A
    exact matrixBall_phase_iff z hz A
  simpa only [he] using h

private theorem circleAverage_matrixBall (f : ParameterMatrix → ℂ)
    (hf : DifferentiableOn ℂ f matrixBall) (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    Real.circleAverage (fun z : ℂ => f (z • A)) 0 1 = f 0 := by
  have hclosed : MapsTo (fun z : ℂ => z • A) (closedBall 0 1) matrixBall := by
    intro z hz
    exact matrixBall_smul_mem A hA z (by simpa only [mem_closedBall, dist_zero_right] using hz)
  have hd : DifferentiableOn ℂ (fun z : ℂ => f (z • A)) (closedBall 0 1) :=
    hf.comp (differentiable_id.smul_const A).differentiableOn hclosed
  have hmean := DiffContOnCl.circleAverage (R := 1) (c := (0 : ℂ))
    (by simpa only [abs_one] using hd.diffContOnCl_ball (c := (0 : ℂ)) (R := 1) (Subset.refl _))
  simpa using hmean

private theorem integrableOn_matrixBall_weight_phase (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1)
    (f : ParameterMatrix → ℂ)
    (hf : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) :
    IntegrableOn (fun A => normalizingDeterminant A ^ m • f (z • A)) matrixBall := by
  have h := ((parameterMatrix_phase_measurePreserving z hz).integrableOn_comp_preimage
    (parameterMatrixPhaseEquiv z hz).toHomeomorph.measurableEmbedding).2 hf
  have he : (fun A : ParameterMatrix => z • A) ⁻¹' matrixBall = matrixBall := by
    ext A
    exact matrixBall_phase_iff z hz A
  rw [he] at h
  change IntegrableOn (fun A => normalizingDeterminant (z • A) ^ m • f (z • A)) matrixBall at h
  simpa only [normalizingDeterminant_phase z hz] using h

private theorem integral_matrixBall_weight_phase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) (z : ℂ) (hz : ‖z‖ = 1) (f : ParameterMatrix → E) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m • f (z • A)) =
      ∫ A in matrixBall, normalizingDeterminant A ^ m • f A := by
  simpa only [normalizingDeterminant_phase z hz] using
    integral_matrixBall_phase z hz (fun A => normalizingDeterminant A ^ m • f A)
end CVQKD.Resolution
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder ComplexConjugate CVQKD.Resolution Matrix.Norms.Elementwise
open MeasureTheory Set Metric
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem solution (m : ℕ) (f : ParameterMatrix → ℂ)
    (hfm : Measurable f) (hfd : DifferentiableOn ℂ f matrixBall)
    (hfi : IntegrableOn (fun A => normalizingDeterminant A ^ m • f A) matrixBall) :
    (∫ A in matrixBall, normalizingDeterminant A ^ m • f A) =
      (∫ A in matrixBall, normalizingDeterminant A ^ m) • f 0 := by
  let ν : Measure ParameterMatrix := volume.restrict matrixBall
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  let F : ℝ → ParameterMatrix → ℂ := fun θ A =>
    normalizingDeterminant A ^ m • f (circleMap 0 1 θ • A)
  have hz (θ : ℝ) : ‖circleMap 0 1 θ‖ = 1 := by simp
  have hrot : Continuous (fun p : ℝ × ParameterMatrix => circleMap 0 1 p.1 • p.2) := by
    fun_prop
  have hF : Measurable (Function.uncurry F) :=
    ((continuous_normalizingDeterminant.measurable.comp measurable_snd).pow_const m).smul
      (hfm.comp hrot.measurable)
  have hs (θ : ℝ) : Integrable (F θ) ν :=
    integrableOn_matrixBall_weight_phase m _ (hz θ) f hfi
  have hnorm (θ : ℝ) : (∫ A, ‖F θ A‖ ∂ν) =
      ∫ A in matrixBall, ‖normalizingDeterminant A ^ m • f A‖ := by
    simpa only [F, ν, normalizingDeterminant_phase _ (hz θ)] using
      integral_matrixBall_phase _ (hz θ) (fun A => ‖normalizingDeterminant A ^ m • f A‖)
  have hi : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hs, ?_⟩
    change Integrable (fun θ => ∫ A, ‖F θ A‖ ∂ν) μ
    simp_rw [hnorm]
    exact integrable_const _
  have hswap := integral_integral_swap hi
  have hint (θ : ℝ) : (∫ A, F θ A ∂ν) =
      ∫ A in matrixBall, normalizingDeterminant A ^ m • f A :=
    integral_matrixBall_weight_phase m _ (hz θ) f
  have hmean (A : ParameterMatrix) (hA : A ∈ matrixBall) :
      (2 * Real.pi)⁻¹ • (∫ θ, F θ A ∂μ) = normalizingDeterminant A ^ m • f 0 := by
    rw [show (∫ θ, F θ A ∂μ) = normalizingDeterminant A ^ m •
      ∫ θ in Ioc 0 (2 * Real.pi), f (circleMap 0 1 θ • A) by
        exact integral_smul _ _]
    rw [smul_comm]
    have hc := circleAverage_matrixBall f hfd A hA
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le (by positivity)] at hc
    rw [hc]
  calc
    _ = (2 * Real.pi)⁻¹ • (∫ θ, ∫ A, F θ A ∂ν ∂μ) := by
      simp_rw [hint]
      simp only [integral_const, μ, Measure.real, Measure.restrict_apply_univ,
        Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi)]
      rw [inv_smul_smul₀ (by positivity : 2 * Real.pi ≠ 0)]
    _ = (2 * Real.pi)⁻¹ • (∫ A, ∫ θ, F θ A ∂μ ∂ν) := congrArg _ hswap
    _ = ∫ A, (2 * Real.pi)⁻¹ • (∫ θ, F θ A ∂μ) ∂ν := (integral_smul _ _).symm
    _ = ∫ A in matrixBall, normalizingDeterminant A ^ m • f 0 := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_matrixBall] with A hA
      exact hmean A hA
    _ = _ := integral_smul_const _ _
