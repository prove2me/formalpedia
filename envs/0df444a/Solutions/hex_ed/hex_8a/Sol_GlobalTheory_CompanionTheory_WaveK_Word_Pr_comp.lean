-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveK.Word.Pr.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:56:14.616955+00:00
-- url     : https://prove2.me/submissions/2643d4d8-77fc-4581-9940-eeeb76cd08af

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AverageDerivativeL1Bound
import Definitions.hex_2c.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveSolutionExistence
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_92.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveK GlobalTheory.CompanionTheory.WaveK.Word
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
variable {μ} {φ : Mat n → V}
namespace GlobalTheory.CompanionTheory.WaveK.Word
namespace Pr
theorem _root_.solution {D₁ D₂ : (Mat n → (V →L[ℂ] V)) → Mat n → (V →L[ℂ] V)} {C₁ C₂ : (Mat n → V) → Mat n → V}
    (h₁ : Pr μ φ D₁ C₁) (h₂ : Pr μ φ D₂ C₂) : Pr μ φ (fun f => D₁ (D₂ f)) (fun f => C₁ (C₂ f)) := by
  refine ⟨fun f f' h => h₁.1 _ _ (h₂.1 _ _ h), fun K hK => ?_⟩
  obtain ⟨c₂, e₂⟩ := h₂.2 K hK
  obtain ⟨c₁, e₁⟩ := h₁.2 _ c₂
  exact ⟨c₁, fun x hx => (h₁.1 _ _ e₂ hx).trans (e₁ hx)⟩
end Pr
end GlobalTheory.CompanionTheory.WaveK.Word
