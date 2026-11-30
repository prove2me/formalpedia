-- Prove2me | Theorems.hex_3e.hex_47.Thm_GlobalTheory_CompanionTheory_ThetaSpan_linearIndependent_of_law
-- name    : GlobalTheory.CompanionTheory.ThetaSpan.linearIndependent_of_law
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:09:53.060987+00:00
-- url     : https://prove2.me/theorems/3e47244b-d3c1-5083-a888-9381be52031e
-- title:
--   Theta Span: linear Independent of law
-- statement:
--   The Theta Span construction uses the linear Independent of law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L284-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ThetaFunctionSupBound.lean#L284-L325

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

theorem GlobalTheory.CompanionTheory.ThetaSpan.linearIndependent_of_law (Λ : Submodule ℤ (Fin g → ℂ))
    (huni : ∀ w : Fin g → ℂ, (∀ l : Λ, ∃ k : ℤ, (hh Hm w l).im = k) → w ∈ Λ)
    {J : Type} [Fintype J] (ρ : J → Fin g → ℂ) (hρ : ∀ a b, ρ a - ρ b ∈ Λ → a = b)
    (e : J → (Fin g → ℂ) → ℂ) (he : ∀ a, e a ≠ 0) (T : Λ → Fin g → ℂ)
    (A : Λ → (Fin g → ℂ) → ℂ) (hA : ∀ l w, A l w ≠ 0)
    (hlaw : ∀ a l w, e a (w + T l) = A l w * psi Hm Λ (ρ a) (Multiplicative.ofAdd l) * e a w) :
    LinearIndependent ℂ e := by sorry
