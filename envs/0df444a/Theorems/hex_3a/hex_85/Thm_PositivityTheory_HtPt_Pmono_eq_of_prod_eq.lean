-- Prove2me | Theorems.hex_3a.hex_85.Thm_PositivityTheory_HtPt_Pmono_eq_of_prod_eq
-- name    : PositivityTheory.HtPt.Pmono.eq_of_prod_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T23:26:16.946466+00:00
-- url     : https://prove2.me/theorems/3a8595d0-2433-4a59-8102-f0f016ca8791
-- title:
--   Pmono: eq of prod eq
-- statement:
--   The Pmono construction uses the eq of prod eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/PmonoCount.lean#L31-L43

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

theorem PositivityTheory.HtPt.Pmono.eq_of_prod_eq {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι → NNReal) (ha : ∀ i, 0 < a i)
    (hab : ∀ i, a i ≤ b i) (h : ∏ i, b i = ∏ i, a i) (i : ι) : b i = a i := by sorry
