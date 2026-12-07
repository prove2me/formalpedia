-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GaInt.ga_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:09:46.510945+00:00
-- url     : https://prove2.me/submissions/1f5dcae4-8ca5-400c-b71d-28d3ee2a5f2d

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_8f.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantLePowNeg
import Definitions.hex_1e.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralMajorantTorusLtTop
import Theorems.hex_14.hex_b8.Thm_GlobalTheory_CompanionTheory_PerUC_GaInt_measurable_ga
import Theorems.hex_fd.hex_eb.Thm_GlobalTheory_CompanionTheory_PerUC_GaInt_ga_nonneg
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_CompanionTheory_PerUC_GaInt_inner_le
import Theorems.hex_4e.hex_8f.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_kern_le
import Theorems.hex_0d.hex_ce.Thm_GlobalTheory_CompanionTheory_MajGm_finite_Q
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_CompanionTheory_MajGm_inner_le
import Theorems.hex_1a.hex_33.Thm_GlobalTheory_CompanionTheory_MajGm_lint_rows
import Theorems.hex_e0.hex_e1.Thm_GlobalTheory_CompanionTheory_MajGm_measurable_kern


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GaInt
namespace GlobalTheory.CompanionTheory.PerUC.GaInt
theorem _root_.solution : ∀ σ : ℝ, 0 < σ → σ < 1 → Measurable (GlobalTheory.CompanionTheory.PerUC.ga σ 4) ∧
    (∀ h, 0 ≤ GlobalTheory.CompanionTheory.PerUC.ga σ 4 h) ∧
    ∫⁻ h : Ad3.K.LC.M22, ENNReal.ofReal (GlobalTheory.CompanionTheory.PerUC.ga σ 4 h) < ⊤ := by
  intro σ hσ0 hσ1
  refine ⟨measurable_ga σ 4, ga_nonneg σ 4, ?_⟩
  obtain ⟨K, hK, hker⟩ := KernInt.lintegral_kern_le (1 - σ) (by linarith)
  obtain ⟨K', hK', hker'⟩ := KernInt.lintegral_kern_le (2 - 2 * σ) (by linarith)
  have hQ := GlobalTheory.CompanionTheory.MajGm.finite_Q 4 (by norm_num)
  have hmeas : Measurable fun h : M22 => ENNReal.ofReal (GlobalTheory.CompanionTheory.PerUC.ga σ 4 h) :=
    (measurable_ga σ 4).ennreal_ofReal
  have hf : Measurable fun u : ℂ =>
      ENNReal.ofReal (Real.pi * K) * ENNReal.ofReal (kern (2 - 2 * σ) 1 u) :=
    ((GlobalTheory.CompanionTheory.MajGm.measurable_kern (2 - 2 * σ) 1).ennreal_ofReal).const_mul _
  have hg : Measurable fun x : ℂ => ENNReal.ofReal (((1 + ‖x‖) ^ 4)⁻¹) := by
    refine Measurable.ennreal_ofReal ?_
    fun_prop
  rw [GlobalTheory.CompanionTheory.MajGm.lint_rows _ hmeas]
  calc ∫⁻ a : ℂ × ℂ, ∫⁻ v : ℂ, ∫⁻ y : ℂ,
        ENNReal.ofReal (GlobalTheory.CompanionTheory.PerUC.ga σ 4 ![![a.1, a.2], ![v, y]])
      ≤ ∫⁻ a : ℂ × ℂ, (ENNReal.ofReal (Real.pi * K) * ENNReal.ofReal (kern (2 - 2 * σ) 1 a.1)) *
          ENNReal.ofReal (((1 + ‖a.2‖) ^ 4)⁻¹) :=
        lintegral_mono fun a => inner_le σ K hσ0 hσ1 hK hker a.1 a.2
    _ = (∫⁻ u : ℂ, ENNReal.ofReal (Real.pi * K) * ENNReal.ofReal (kern (2 - 2 * σ) 1 u)) *
          ∫⁻ x : ℂ, ENNReal.ofReal (((1 + ‖x‖) ^ 4)⁻¹) := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul hf.aemeasurable hg.aemeasurable
    _ ≤ (ENNReal.ofReal (Real.pi * K) * ENNReal.ofReal K') *
          ∫⁻ x : ℂ, ENNReal.ofReal (((1 + ‖x‖) ^ 4)⁻¹) := by
        rw [lintegral_const_mul _ (GlobalTheory.CompanionTheory.MajGm.measurable_kern (2 - 2 * σ) 1).ennreal_ofReal]
        gcongr
        exact hker' 1 one_pos
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) hQ
end GlobalTheory.CompanionTheory.PerUC.GaInt
