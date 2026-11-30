-- Prove2me | Theorems.hex_2f.hex_a8.Thm_GlobalTheory_Published_discreteSeriesCoefficientsCuspidal_iff
-- name    : GlobalTheory.Published.discreteSeriesCoefficientsCuspidal_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:58:42.175466+00:00
-- url     : https://prove2.me/theorems/2fa81064-38b4-583b-9a99-2ed945c7815a
-- title:
--   Published: discrete Series Coefficients Cuspidal iff
-- statement:
--   The Published construction uses the discrete Series Coefficients Cuspidal iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesCoefficientsCuspidalIffOneSided.lean#L13-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/DiscreteSeriesUnitary₂/DiscreteSeriesCoefficientsCuspidalIffOneSided.lean#L13-L22

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_a7.hex_00.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesCoefficientsCuspidalIffOneSided_9f829265995ab5e0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Published

theorem GlobalTheory.Published.discreteSeriesCoefficientsCuspidal_iff : DiscreteSeriesCoefficientsCuspidal ↔
    ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsSqIntIrr ε σ →
      ∀ u v : H, IsKFin ε σ u → IsKFin ε σ v →
      ∀ W : Submodule ℂ (Fin n → ℂ), IsIsoC ε W →
      ∀ ν : @Measure (UJ ε) (borel (UJ ε)), @IsHaarSub (UJ ε) _ _ (borel (UJ ε)) (NW ε W) ν →
      ∀ x y : UJ ε,
        @Integrable ℂ _ _ (UJ ε) (borel (UJ ε)) (fun m => ⟪v, σ (umat (x * m * y)) u⟫_ℂ) ν ∧
          @integral (UJ ε) ℂ _ _ (borel (UJ ε)) ν (fun m => ⟪v, σ (umat (x * m * y)) u⟫_ℂ) = 0 := by sorry
