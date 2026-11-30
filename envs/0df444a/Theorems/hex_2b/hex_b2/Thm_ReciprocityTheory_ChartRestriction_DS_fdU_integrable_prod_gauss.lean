-- Prove2me | Theorems.hex_2b.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integrable_prod_gauss
-- name    : ReciprocityTheory.ChartRestriction.DS.fdU_integrable_prod_gauss
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:56:44.843954+00:00
-- url     : https://prove2.me/theorems/2bb29c94-0c74-5789-b248-2f7231168055
-- title:
--   DS: fd U integrable prod gauss
-- statement:
--   The DS construction uses the fd U integrable prod gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/FdUpperA.lean#L50-L53

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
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
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.fdU_integrable_prod_gauss {ε : Fin n → Bool} (b : PCoord ε → ℝ) (hb : ∀ ab, 0 < b ab) :
    Integrable (fun y : PCoord ε → ℂ => ∏ ab : PCoord ε, Real.exp (-b ab * ‖y ab‖ ^ 2)) := by sorry
