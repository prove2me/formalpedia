-- Prove2me | Theorems.hex_1e.hex_62.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_tg_mul_val
-- name    : ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.tg_mul_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:20.889288+00:00
-- url     : https://prove2.me/theorems/1e62e585-5cc4-5771-b4f7-c925e2d395b4
-- title:
--   Positive Triangular Set: tg mul val
-- statement:
--   The Positive Triangular Set construction uses the tg mul val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L119-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/TriUniq.lean#L119-L119

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet

theorem ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.tg_mul_val (a b : TG N) : (a * b).1 = triCoOf (upMat b.1 * upMat a.1) := by sorry
