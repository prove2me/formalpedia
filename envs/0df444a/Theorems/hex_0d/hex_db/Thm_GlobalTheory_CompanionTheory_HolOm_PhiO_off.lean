-- Prove2me | Theorems.hex_0d.hex_db.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_off
-- name    : GlobalTheory.CompanionTheory.HolOm.PhiO_off
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:58:45.210747+00:00
-- url     : https://prove2.me/theorems/0ddb1448-4280-5297-a186-9d2cceb9c72b
-- title:
--   Hol Om: Phi O off
-- statement:
--   The Hol Om construction uses the Phi O off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L235-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L235-L237

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_bc.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HolomorphicFunctionFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix ReciprocityTheory.ChartRestriction.DS.S7
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HolOm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
open PositivityTheory.RgDs.K

theorem GlobalTheory.CompanionTheory.HolOm.PhiO_off {μ : Fin n → ℤ} {z : Matrix (Fin n) (Fin n) ℂ} (hz : z ∉ OmegaSet n) :
    PhiO μ z = 0 := by sorry
