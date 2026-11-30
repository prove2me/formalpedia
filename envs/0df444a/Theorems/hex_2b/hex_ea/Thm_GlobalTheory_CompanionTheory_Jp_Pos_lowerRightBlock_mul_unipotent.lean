-- Prove2me | Theorems.hex_2b.hex_ea.Thm_GlobalTheory_CompanionTheory_Jp_Pos_lowerRightBlock_mul_unipotent
-- name    : GlobalTheory.CompanionTheory.Jp.Pos.lowerRightBlock_mul_unipotent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:53:12.777684+00:00
-- url     : https://prove2.me/theorems/2bea639e-89cc-5dbf-af6f-7c4625b5d8a6
-- title:
--   Pos: lower Right Block mul unipotent
-- statement:
--   The Pos construction uses the lower Right Block mul unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PositivityStatement.lean#L31-L39

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}

theorem GlobalTheory.CompanionTheory.Jp.Pos.lowerRightBlock_mul_unipotent (g : GL (Ix n) k) (Y : Matrix (Fin n) (Fin n) k) :
    dBlk (g * nU Y) = dBlk g + lowerLeftBlock g * Y := by sorry
