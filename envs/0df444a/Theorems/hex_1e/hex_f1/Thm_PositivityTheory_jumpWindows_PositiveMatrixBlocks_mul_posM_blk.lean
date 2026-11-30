-- Prove2me | Theorems.hex_1e.hex_f1.Thm_PositivityTheory_jumpWindows_PositiveMatrixBlocks_mul_posM_blk
-- name    : PositivityTheory.jumpWindows.PositiveMatrixBlocks.mul_posM_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:27:33.048471+00:00
-- url     : https://prove2.me/theorems/1ef188a0-0f88-5fcd-9df0-0da5c44acfa1
-- title:
--   Positive Matrix Blocks: mul pos M blk
-- statement:
--   The Positive Matrix Blocks construction uses the mul pos M blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L69-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/PositiveMatrixBlocks.lean#L69-L88

import Definitions.hex_23.hex_de.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_MirabolicColumnBlock
import Definitions.hex_f0.hex_a2.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_PositiveMatrixBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows
open PositivityTheory.jumpWindows.PositiveMatrixBlocks
variable {R : Type} [CommRing R] {a : ℕ}

theorem PositivityTheory.jumpWindows.PositiveMatrixBlocks.mul_posM_blk (m : ℕ) (y : UnipotentBlockColumnIndex a m m → R) (h : GL (Fin a) R) (hB : GlobalTheory m h) :
    h.val * posM (Subtype.val : UnipotentBlockColumnIndex a m m → Fin a × Fin a) y =
      posM Subtype.val (fun t : UnipotentBlockColumnIndex a m m => ∑ s, h.val t.1.1 s.1.1 * y s) := by sorry
