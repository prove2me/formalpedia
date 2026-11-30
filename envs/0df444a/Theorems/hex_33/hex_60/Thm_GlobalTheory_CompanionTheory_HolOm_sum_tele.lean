-- Prove2me | Theorems.hex_33.hex_60.Thm_GlobalTheory_CompanionTheory_HolOm_sum_tele
-- name    : GlobalTheory.CompanionTheory.HolOm.sum_tele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:58:44.415599+00:00
-- url     : https://prove2.me/theorems/336003be-d5f6-51f0-a9d9-1a512cf56a0a
-- title:
--   Hol Om: sum tele
-- statement:
--   The Hol Om construction uses the sum tele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L188-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L188-L209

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

theorem GlobalTheory.CompanionTheory.HolOm.sum_tele (μ : Fin n → ℤ) (a : Fin n) :
    ∑ i : Fin n, (if a ≤ i then -(μ i - muNext μ i) else 0) = -μ a := by sorry
