-- Prove2me | Theorems.hex_15.hex_4a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_StageAbs_disint_inner
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.disint_inner
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:30:52.144481+00:00
-- url     : https://prove2.me/theorems/154a96f1-d0c7-5e30-b6fd-fe0269784999
-- title:
--   Stage Abs: disint inner
-- statement:
--   The Stage Abs construction uses the disint inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L201-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StagedDisintegrationComposition.lean#L201-L245

import Mathlib
import Definitions.hex_71.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FreeCell
import Definitions.hex_74.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DisintegrationParameterContinuousStatement
import Definitions.hex_35.hex_3a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_DisintegrationDensityExists
import Definitions.hex_80.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GlobalVolumeRankOneProduct
import Definitions.hex_dd.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StagedDisintegrationComposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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

theorem GlobalTheory.CompanionTheory.WeilSiegel.StageAbs.disint_inner [AddCommGroup H₃] [IsTopologicalAddGroup H₃] {δ : Measure D}
    {ν₃ : Measure H₃} (α : Measure A) (ρ : Measure P) [ν₃.IsAddHaarMeasure]
    [IsLocallyFiniteMeasure α] [IsLocallyFiniteMeasure ρ]
    {f₃ : D → Y₃} {ι₃ : H₃ → Y₃} {q₃ : D → H₃} {U₃ : Set D} {m₃ : H₃ → Measure D}
    (hU₃ : IsOpen U₃) (hq₃ : Continuous q₃) (hι₃ : Function.Injective ι₃)
    (hf₃ : ∀ v, f₃ v = ι₃ (q₃ v)) (hm₃ : IsFibreFamily δ f₃ ι₃ U₃ ν₃ univ m₃)
    {q₁ : V₁ → H₁} (hq₁ : Continuous q₁) {Q : H₁ × P × A → H₃} (hQ : Continuous Q)
    {ψ : V₁ × A × P × D → ℝ} (hψc : Continuous ψ) (hψt : ∀ p, p.2.2.2 ∉ U₃ → ψ p = 0)
    {θ : (V₁ × A × P) × H₃ → ℝ} (hθc : Continuous θ)
    (hθ : ∀ x a s Z, ∫⁻ Y, ENNReal.ofReal (ψ (x, a, s, Y)) ∂(m₃ Z) =
      ENNReal.ofReal (θ ((x, a, s), Z)))
    {ξ : V₁ × P × H₃ → ℝ}
    (hξ : ∀ x s Z, ∫⁻ a, ENNReal.ofReal (θ ((x, a, s), Z - Q (q₁ x, s, a))) ∂α =
      ENNReal.ofReal (ξ (x, s, Z)))
    {f : H₁ × P × H₃ → ℝ≥0∞} (hf : Measurable f) (x : V₁) :
    ∫⁻ a, ∫⁻ s, ∫⁻ Y, ENNReal.ofReal (ψ (x, a, s, Y)) * f (q₁ x, s, q₃ Y + Q (q₁ x, s, a))
        ∂δ ∂ρ ∂α =
      ∫⁻ s, ∫⁻ Z, f (q₁ x, s, Z) * ENNReal.ofReal (ξ (x, s, Z)) ∂ν₃ ∂ρ := by sorry
