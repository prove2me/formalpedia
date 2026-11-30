-- Prove2me | Theorems.hex_17.hex_e7.Thm_GlobalTheory_CompanionTheory_HolOm_PhiO_lower
-- name    : GlobalTheory.CompanionTheory.HolOm.PhiO_lower
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:58:45.554376+00:00
-- url     : https://prove2.me/theorems/17e748cf-c484-524b-a8d4-d5e539cfcd81
-- title:
--   Hol Om: Phi O lower
-- statement:
--   The Hol Om construction uses the Phi O lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L294-L308
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L294-L308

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

theorem GlobalTheory.CompanionTheory.HolOm.PhiO_lower (μ : Fin n → ℤ) {a b : Fin n} (hab : b < a) :
    lop (Matrix.single a b 1) (PhiO μ) = 0 := by sorry
