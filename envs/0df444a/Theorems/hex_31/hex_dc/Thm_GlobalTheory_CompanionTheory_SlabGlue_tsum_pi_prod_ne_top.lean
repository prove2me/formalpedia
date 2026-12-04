-- Prove2me | Theorems.hex_31.hex_dc.Thm_GlobalTheory_CompanionTheory_SlabGlue_tsum_pi_prod_ne_top
-- name    : GlobalTheory.CompanionTheory.SlabGlue.tsum_pi_prod_ne_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:21:26.294635+00:00
-- url     : https://prove2.me/theorems/31dcfffb-bf38-5552-95eb-ea4f44cd9d9e
-- title:
--   Slab Glue: tsum pi prod ne top
-- statement:
--   The Slab Glue construction uses the tsum pi prod ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L14-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SetLIntegralLeOfBound.lean#L14-L31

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

theorem GlobalTheory.CompanionTheory.SlabGlue.tsum_pi_prod_ne_top : ∀ (m : ℕ) (f : Fin m → ℕ → ℝ≥0∞), (∀ j, ∑' k, f j k ≠ ⊤) →
    ∑' s : Fin m → ℕ, ∏ j, f j (s j) ≠ ⊤ := by sorry
