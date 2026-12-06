-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.stage_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:25.610236+00:00
-- url     : https://prove2.me/submissions/fd385e1d-53cd-464d-bc9d-fa5a86ebfe0f

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_56.hex_dc.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_lintegral_ofReal_fibre
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_85.hex_9f.Thm_GlobalTheory_CompanionTheory_SW_WittE_IsIsom_comp
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_97.hex_11.Thm_GlobalTheory_T_disintegration_parameter_continuous
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStage
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
open Set Filter
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (IsFibreFamily)
variable {V₁ D H₁ H₃ A P Y₁ Y₃ : Type}
  [TopologicalSpace V₁] [T2Space V₁] [LocallyCompactSpace V₁] [SecondCountableTopology V₁]
  [MeasurableSpace V₁] [BorelSpace V₁]
  [TopologicalSpace D] [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
  [MeasurableSpace D] [BorelSpace D]
  [TopologicalSpace H₁] [T2Space H₁] [LocallyCompactSpace H₁] [SecondCountableTopology H₁]
  [MeasurableSpace H₁] [BorelSpace H₁]
  [TopologicalSpace H₃] [T2Space H₃] [LocallyCompactSpace H₃] [SecondCountableTopology H₃]
  [MeasurableSpace H₃] [BorelSpace H₃]
  [TopologicalSpace A] [T2Space A] [LocallyCompactSpace A] [SecondCountableTopology A]
  [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace P] [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [MeasurableSpace P] [BorelSpace P]
namespace GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
theorem _root_.solution {μ₁ : Measure V₁} {ν₁ : Measure H₁} {f₁ : V₁ → Y₁} {ι₁ : H₁ → Y₁} {q₁ : V₁ → H₁}
    {U₁ : Set V₁} {m₁ : H₁ → Measure V₁} (hU₁ : IsOpen U₁) (hq₁ : Continuous q₁)
    (hι₁ : Function.Injective ι₁) (hf₁ : ∀ v, f₁ v = ι₁ (q₁ v))
    (hm₁ : IsFibreFamily μ₁ f₁ ι₁ U₁ ν₁ univ m₁) {ξ : V₁ × P × H₃ → ℝ} (hξc : Continuous ξ)
    (hξs : HasCompactSupport ξ) (hξt : ∀ y ∈ tsupport ξ, y.1 ∈ U₁) (hξ0 : ∀ y, 0 ≤ ξ y) :
    Continuous (fun z : H₁ × P × H₃ => ∫⁻ x, ENNReal.ofReal (ξ (x, z.2.1, z.2.2)) ∂(m₁ z.1)) := by
  let e : ((P × H₃) × V₁) ≃ₜ (V₁ × P × H₃) := Homeomorph.prodComm _ _
  have hc : Continuous (ξ ∘ e) := hξc.comp e.continuous
  have hs : HasCompactSupport (ξ ∘ e) := hξs.comp_homeomorph e
  have hU : ∀ p ∈ tsupport (ξ ∘ e), p.2 ∈ U₁ := fun p hp => by
    rw [tsupport_comp_eq_preimage] at hp
    exact hξt _ hp
  obtain ⟨c1, -, -⟩ := GlobalTheory.T.disintegration_parameter_continuous V₁ H₁ Y₁ (P × H₃) μ₁ ν₁ f₁ ι₁ q₁ U₁ m₁ hU₁ hq₁ hι₁ hf₁ hm₁
    (ξ ∘ e) hc hs hU
  have e1 : (fun z : H₁ × P × H₃ => ∫⁻ x, ENNReal.ofReal (ξ (x, z.2.1, z.2.2)) ∂(m₁ z.1)) =
      fun z => ENNReal.ofReal (∫ v, (ξ ∘ e) (z.2, v) ∂(m₁ z.1)) := by
    funext z
    exact lintegral_ofReal_fibre hm₁ hc hs hU (fun p => hξ0 _) z.2 z.1
  rw [e1]
  exact ENNReal.continuous_ofReal.comp (c1.comp (continuous_snd.prodMk continuous_fst))
end GlobalTheory.CompanionTheory.WeilSiegel.StageAbs
