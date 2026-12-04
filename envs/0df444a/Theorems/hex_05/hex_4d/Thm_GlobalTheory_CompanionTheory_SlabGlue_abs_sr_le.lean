-- Prove2me | Theorems.hex_05.hex_4d.Thm_GlobalTheory_CompanionTheory_SlabGlue_abs_sr_le
-- name    : GlobalTheory.CompanionTheory.SlabGlue.abs_sr_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:20:43.13237+00:00
-- url     : https://prove2.me/theorems/054d205c-027c-54b5-8f8e-7f06739b842c
-- title:
--   Slab Glue: abs sr le
-- statement:
--   The Slab Glue construction uses the abs sr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L106-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L106-L114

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

theorem GlobalTheory.CompanionTheory.SlabGlue.abs_sr_le {n : ℕ} (y : Fin n → ℝ) (hy : ∀ i, |y i| ≤ n) (r : ℕ) :
    |sr y r| ≤ 2 * n := by sorry
