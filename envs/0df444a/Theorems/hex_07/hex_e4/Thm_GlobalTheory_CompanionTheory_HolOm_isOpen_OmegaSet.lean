-- Prove2me | Theorems.hex_07.hex_e4.Thm_GlobalTheory_CompanionTheory_HolOm_isOpen_OmegaSet
-- name    : GlobalTheory.CompanionTheory.HolOm.isOpen_OmegaSet
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:58:39.661142+00:00
-- url     : https://prove2.me/theorems/07e4a9c5-1128-58ca-8244-acd754136d20
-- title:
--   Hol Om: is Open Omega Set
-- statement:
--   The Hol Om construction uses the is Open Omega Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HolomorphicFunctionFacts.lean#L30-L35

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

theorem GlobalTheory.CompanionTheory.HolOm.isOpen_OmegaSet (n : ℕ) : IsOpen (OmegaSet n) := by sorry
