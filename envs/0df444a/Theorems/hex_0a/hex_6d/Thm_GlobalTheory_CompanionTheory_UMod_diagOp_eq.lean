-- Prove2me | Theorems.hex_0a.hex_6d.Thm_GlobalTheory_CompanionTheory_UMod_diagOp_eq
-- name    : GlobalTheory.CompanionTheory.UMod.diagOp_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:43:27.405937+00:00
-- url     : https://prove2.me/theorems/0a6d46c8-e0dd-5284-a9f0-77988b762435
-- title:
--   UMod: diag Op eq
-- statement:
--   The UMod construction uses the diag Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L39-L40

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_c8.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryModelHolds
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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

theorem GlobalTheory.CompanionTheory.UMod.diagOp_eq {ι : Type} {d : ℕ} (blk : Fin d → ι) (c : ι → ℂ) :
    diagOp blk c = op (Matrix.diagonal fun j => c (blk j)) := by sorry
