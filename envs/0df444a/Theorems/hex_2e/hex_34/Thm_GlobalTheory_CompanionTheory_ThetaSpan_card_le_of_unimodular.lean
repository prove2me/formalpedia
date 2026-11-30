-- Prove2me | Theorems.hex_2e.hex_34.Thm_GlobalTheory_CompanionTheory_ThetaSpan_card_le_of_unimodular
-- name    : GlobalTheory.CompanionTheory.ThetaSpan.card_le_of_unimodular
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:09:30.653174+00:00
-- url     : https://prove2.me/theorems/2e34e240-ab44-5139-aaed-c504a9505528
-- title:
--   Theta Span: card le of unimodular
-- statement:
--   The Theta Span construction uses the card le of unimodular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L186-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L186-L269

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FourierCoeffUnitCubeTranslateOfEntirePeriodic
import Definitions.hex_21.hex_53.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EntirePeriodicEqZeroOfFourierCoeffEqZero
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependent
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_9c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_CardLePowOfLinearIndependentThetaPrincipal
import Definitions.hex_8b.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ThetaFunctionSupBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaSpan
open Complex Matrix Filter Topology
variable {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}

theorem GlobalTheory.CompanionTheory.ThetaSpan.card_le_of_unimodular (Λ : Submodule ℤ (Fin g → ℂ)) [hd : DiscreteTopology Λ]
    (hs : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re)
    (χ : Λ → ℂ) (hχ : ∀ l, ‖χ l‖ = 1)
    (hint : ∀ l l' : Λ, ∃ k : ℤ, (hh Hm l l').im = k)
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    (n : ℕ) (hn : 1 ≤ n) (N : ℕ) (f : Fin N → (Fin g → ℂ) → ℂ)
    (hf : ∀ k, Differentiable ℂ (f k) ∧ ∀ (l : Λ) z, f k (z + l) =
      (χ l * cexp (Real.pi * hh Hm z l + Real.pi / 2 * hh Hm l l)) ^ n * f k z)
    (hli : LinearIndependent ℂ f) : N ≤ n ^ g := by sorry
