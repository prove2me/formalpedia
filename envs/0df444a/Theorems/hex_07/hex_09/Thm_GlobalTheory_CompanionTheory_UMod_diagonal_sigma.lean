-- Prove2me | Theorems.hex_07.hex_09.Thm_GlobalTheory_CompanionTheory_UMod_diagonal_sigma
-- name    : GlobalTheory.CompanionTheory.UMod.diagonal_sigma
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:41:21.275035+00:00
-- url     : https://prove2.me/theorems/0709e0f9-bbba-560d-a816-311c106258a4
-- title:
--   UMod: diagonal sigma
-- statement:
--   The UMod construction uses the diagonal sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L146-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L146-L156

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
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
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UMod

theorem GlobalTheory.CompanionTheory.UMod.diagonal_sigma {ι : Type} [DecidableEq ι] {κ : ι → Type} [∀ i, DecidableEq (κ i)]
    (c : ι → ℂ) : (Matrix.diagonal fun j : (Σ i, κ i) => c j.1) =
      Matrix.blockDiagonal' fun i => c i • (1 : Matrix (κ i) (κ i) ℂ) := by sorry
