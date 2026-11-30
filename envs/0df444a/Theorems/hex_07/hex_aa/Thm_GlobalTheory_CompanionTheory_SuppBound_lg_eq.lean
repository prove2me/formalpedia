-- Prove2me | Theorems.hex_07.hex_aa.Thm_GlobalTheory_CompanionTheory_SuppBound_lg_eq
-- name    : GlobalTheory.CompanionTheory.SuppBound.lg_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T22:24:48.206302+00:00
-- url     : https://prove2.me/theorems/07aa1b03-38db-57dd-bc14-50f52fc7e3a4
-- title:
--   Supp Bound: lg eq
-- statement:
--   The Supp Bound construction uses the lg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L443-L448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceMulConjTranspose.lean#L443-L448

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_8e.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceMulConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SuppBound
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.SuppBound.lg_eq (y : Matrix (Fin n) (Fin n) ℂ) : PositivityTheory.RgBcC.lg y = Real.log (1 + (fr y + fr y⁻¹)) := by sorry
