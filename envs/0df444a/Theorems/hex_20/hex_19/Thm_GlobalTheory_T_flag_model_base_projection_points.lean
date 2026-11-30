-- Prove2me | Theorems.hex_20.hex_19.Thm_GlobalTheory_T_flag_model_base_projection_points
-- name    : GlobalTheory.T.flag_model_base_projection_points
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:32:45.219146+00:00
-- url     : https://prove2.me/theorems/2019b22d-112f-512b-bee4-a389a1760a62
-- title:
--   T: flag model base projection points
-- statement:
--   The T construction uses the flag model base projection points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelBaseProjectionPointsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagModelBaseProjectionPointsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_a5.hex_16.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPointsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flag_model_base_projection_points : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (Φ : Type) [Field Φ] (y : (Σ k, ι k) → Φ) (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (M : FlagModel y Ψ N j), (∀ z ∈ mcPts (mCoordIdeal y), basePart M.blk z ∈ mcPts (mCoordIdeal M.x)) ∧ (∀ zb ∈ mcPts (mCoordIdeal M.x), ∃ F, M.IsFrame F ∧ M.GoodAt F (mCoordIdeal zb)) ∧ ∀ F, M.IsFrame F → ∀ z : (Σ k, ι k) → ℂ, basePart M.blk z ∈ mcPts (mCoordIdeal M.x) → M.GoodAt F (mCoordIdeal (basePart M.blk z)) → (∀ k, basePart M.blk z ⟨k, F.c k⟩ = 1) → (z ∈ mcPts (mCoordIdeal y) ↔ ∃ h, M.IsFlagOf F z h) := by sorry
