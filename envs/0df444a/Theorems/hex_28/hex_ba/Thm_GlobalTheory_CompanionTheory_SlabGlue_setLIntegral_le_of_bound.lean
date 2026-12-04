-- Prove2me | Theorems.hex_28.hex_ba.Thm_GlobalTheory_CompanionTheory_SlabGlue_setLIntegral_le_of_bound
-- name    : GlobalTheory.CompanionTheory.SlabGlue.setLIntegral_le_of_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:03.483356+00:00
-- url     : https://prove2.me/theorems/28ba0692-cb5f-5b5a-a3ef-9b1dc6230340
-- title:
--   Slab Glue: set LIntegral le of bound
-- statement:
--   The Slab Glue construction uses the set LIntegral le of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L125-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L125-L139

import Mathlib
import Definitions.hex_9e.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_L2DecayOfCountEscape
import Definitions.hex_56.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabGlue
open PositivityTheory.Rg.Rs.An

theorem GlobalTheory.CompanionTheory.SlabGlue.setLIntegral_le_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : Measurable f) (A : Set α) (c : ℝ≥0∞) (h : ∀ g ∈ A, f g ≤ c) :
    ∫⁻ g in A, f g ∂μ ≤ c * μ A := by sorry
