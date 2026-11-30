-- Prove2me | Theorems.hex_46.hex_a4.Thm_PositivityTheory_HtPt_Pmono_prod_digits_sq
-- name    : PositivityTheory.HtPt.Pmono.prod_digits_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:50:39.476914+00:00
-- url     : https://prove2.me/theorems/46a45fa4-a138-5880-b38f-3370d4c55770
-- title:
--   Pmono: prod digits sq
-- statement:
--   The Pmono construction uses the prod digits sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L8-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L8-L29

import Mathlib
import Definitions.hex_10.hex_a3.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_PmonoCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Pmono

theorem PositivityTheory.HtPt.Pmono.prod_digits_sq (p f : ℕ) (P : NNReal) (y : Fin f → NNReal) (hy : ∀ n, y n ^ (p - 1) = P) :
    (∏ d : Fin f → Fin p, ∏ n, y n ^ (d n : ℕ)) ^ 2 = P ^ (f * p ^ f) := by sorry
