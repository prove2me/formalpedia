-- Prove2me | Theorems.hex_0e.hex_f4.Thm_GlobalTheory_CompanionTheory_HolOm_PhiM_scale
-- name    : GlobalTheory.CompanionTheory.HolOm.PhiM_scale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:44.433482+00:00
-- url     : https://prove2.me/theorems/0ef4cb55-ee87-59f1-838d-de427cd27051
-- title:
--   Hol Om: Phi M scale
-- statement:
--   The Hol Om construction uses the Phi M scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L211-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L211-L225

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

theorem GlobalTheory.CompanionTheory.HolOm.PhiM_scale (μ : Fin n → ℤ) (a : Fin n) {s : ℂ} (z : Matrix (Fin n) (Fin n) ℂ) (hs : 1 + s ≠ 0) :
    PhiM μ (z + s • (Matrix.single a a 1 * z)) = (1 + s) ^ (-μ a) * PhiM μ z := by sorry
