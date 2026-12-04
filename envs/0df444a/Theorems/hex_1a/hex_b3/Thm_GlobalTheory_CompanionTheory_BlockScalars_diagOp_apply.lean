-- Prove2me | Theorems.hex_1a.hex_b3.Thm_GlobalTheory_CompanionTheory_BlockScalars_diagOp_apply
-- name    : GlobalTheory.CompanionTheory.BlockScalars.diagOp_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T13:42:48.383379+00:00
-- url     : https://prove2.me/theorems/1ab3a90a-407f-5ec4-a5ee-dc9728416f68
-- title:
--   Block Scalars: diag Op apply
-- statement:
--   The Block Scalars construction uses the diag Op apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalAlgebraHolds.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalAlgebraHolds.lean#L8-L11

import Mathlib
import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_f8.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalAlgebraHolds
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.BcB.F.Eig
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockScalars

theorem GlobalTheory.CompanionTheory.BlockScalars.diagOp_apply {ι : Type} {d : ℕ} (blk : Fin d → ι) (c : ι → ℂ)
    (x : EuclideanSpace ℂ (Fin d)) (j : Fin d) :
    (diagOp blk c x) j = c (blk j) * x j := by sorry
