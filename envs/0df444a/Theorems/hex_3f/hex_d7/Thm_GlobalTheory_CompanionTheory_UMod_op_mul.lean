-- Prove2me | Theorems.hex_3f.hex_d7.Thm_GlobalTheory_CompanionTheory_UMod_op_mul
-- name    : GlobalTheory.CompanionTheory.UMod.op_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:51:31.050258+00:00
-- url     : https://prove2.me/theorems/3fd70ccb-7435-4742-95eb-e99846227ea1
-- title:
--   UMod: op mul
-- statement:
--   The UMod construction uses the op mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryModelHolds.lean#L19-L21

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

theorem GlobalTheory.CompanionTheory.UMod.op_mul {d : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) : op (P * Q) = op P * op Q := by sorry
