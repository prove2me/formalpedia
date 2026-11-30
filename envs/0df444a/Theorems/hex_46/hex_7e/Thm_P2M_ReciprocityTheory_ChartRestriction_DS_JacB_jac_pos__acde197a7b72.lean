-- Prove2me | Theorems.hex_46.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jac_pos__acde197a7b72
-- name    : P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jac_pos__acde197a7b72
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:25:11.217131+00:00
-- url     : https://prove2.me/theorems/467ed8bb-0480-4d8e-967a-eb997962064c
-- title:
--   P2 M Reciprocity Theory Chart Restriction DS Jac B jac pos  acde197a7b72: P2 M Reciprocity Theory Chart Restriction DS Jac B jac pos  acde197a7b72
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction DS Jac B jac pos  acde197a7b72 construction uses the P2 M Reciprocity Theory Chart Restriction DS Jac B jac pos  acde197a7b72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L76-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/JacBaseA.lean#L76-L78

import Definitions.hex_7c.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarAct
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
import Definitions.hex_80.hex_8b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBaseA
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
open scoped InnerProductSpace Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.JacB
variable {n : ℕ}

theorem P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jac_pos__acde197a7b72 {ε : Fin n → Bool} (y : PCoord ε → ℂ) : 0 < Jac y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«DS».«JacB».«jac_pos'» := P2M_ReciprocityTheory_ChartRestriction_DS_JacB_jac_pos__acde197a7b72
