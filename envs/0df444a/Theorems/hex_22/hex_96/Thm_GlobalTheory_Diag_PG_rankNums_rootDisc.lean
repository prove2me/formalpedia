-- Prove2me | Theorems.hex_22.hex_96.Thm_GlobalTheory_Diag_PG_rankNums_rootDisc
-- name    : GlobalTheory.Diag.PG.rankNums_rootDisc
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:59:26.038238+00:00
-- url     : https://prove2.me/theorems/229643d6-0017-4079-8eb3-d0f5f5db6db3
-- title:
--   PG: rank Nums root Disc
-- statement:
--   The PG construction uses the rank Nums root Disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRootDiscriminantClauses.lean#L8-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalRankNumberBoundsRootDiscriminantClauses.lean#L8-L101

import Mathlib
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SecondLabelsNonempty
import Definitions.hex_0c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalRankNumberBoundsRootDiscriminantClauses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Diag.PG
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG

theorem GlobalTheory.Diag.PG.rankNums_rootDisc :
    ∀ eps CD : ℝ, 0 < eps → eps < 1 / 52 → 3 ≤ CD → ∀ C : ℝ, 0 < C → ∃ x0 : ℝ, ∀ x, x0 ≤ x →
      ∀ m f k lrd Del : ℝ, RankNums x eps CD m f k lrd Del →
        C * (m * (lrd - Real.log 2)) ≤ k ∧ C * (m ^ 3 * x ^ eps * lrd) ≤ k * Real.log k ^ 2 ∧
          lrd ≤ x ^ eps / C := by sorry
