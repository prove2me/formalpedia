-- Prove2me | Theorems.hex_2b.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_SegreChart_adjoin_segre_eq
-- name    : GlobalTheory.CompanionTheory.Ar.SegreChart.adjoin_segre_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:51:24.099216+00:00
-- url     : https://prove2.me/theorems/2b9013fd-94e5-525c-ae0f-3eb7a4cf8eda
-- title:
--   Segre Chart: adjoin segre eq
-- statement:
--   The Segre Chart construction uses the adjoin segre eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsStandardSmoothLocalization.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsStandardSmoothLocalization.lean#L29-L43

import Mathlib
import Definitions.hex_45.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncChartPoint
import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_a5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsNeZeroIsStandardSmoothOfRelativeDimension
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_90.hex_75.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_JacobianSmoothness_RingKrullDimLeRingKrullDimQuotientAddOne
import Definitions.hex_4f.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStandardSmoothLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SegreChart
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.HilbertSamuel
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]

theorem GlobalTheory.CompanionTheory.Ar.SegreChart.adjoin_segre_eq (y : (Σ k, ι k) → Ω) {N : ℕ} (E : Fin (N + 1) ≃ ((k : K) → ι k)) (c₀ : Fin (N + 1))
    (hc : ∀ k, y ⟨k, E c₀ k⟩ ≠ 0) :
    IntermediateField.adjoin ℚ (Set.range fun j => (∏ k, y ⟨k, E j k⟩) / ∏ k, y ⟨k, E c₀ k⟩) =
      blockFnField y := by sorry
