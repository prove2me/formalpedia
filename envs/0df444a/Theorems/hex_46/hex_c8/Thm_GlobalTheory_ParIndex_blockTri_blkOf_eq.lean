-- Prove2me | Theorems.hex_46.hex_c8.Thm_GlobalTheory_ParIndex_blockTri_blkOf_eq
-- name    : GlobalTheory.ParIndex.blockTri_blkOf_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:44:06.002795+00:00
-- url     : https://prove2.me/theorems/46c8ef76-ee06-5d89-9ba4-794d478fe86c
-- title:
--   Par Index: block Tri blk Of eq
-- statement:
--   The Par Index construction uses the block Tri blk Of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockPartitionOfEqTwoBlock.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockPartitionOfEqTwoBlock.lean#L35-L37

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.ParIndex.blockTri_blkOf_eq {t : ℕ} (hn : n = r + t) :
    blockTri (κ := κ) (n := n) (blkOf r t) = blockTri (blk2 r) := by sorry
