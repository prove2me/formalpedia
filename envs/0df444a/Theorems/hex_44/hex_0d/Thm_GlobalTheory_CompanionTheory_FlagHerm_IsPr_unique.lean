-- Prove2me | Theorems.hex_44.hex_0d.Thm_GlobalTheory_CompanionTheory_FlagHerm_IsPr_unique
-- name    : GlobalTheory.CompanionTheory.FlagHerm.IsPr.unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:21:08.838734+00:00
-- url     : https://prove2.me/theorems/440dab9a-79eb-5684-8e99-aa1311e9ef80
-- title:
--   Is Pr: unique
-- statement:
--   The Is Pr construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean#L59-L65

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.FlagHerm.IsPr.unique {P P' : Mat n} {U : Set (Fin n → ℂ)} (h : IsPr P U) (h' : IsPr P' U) : P = P' := by sorry
