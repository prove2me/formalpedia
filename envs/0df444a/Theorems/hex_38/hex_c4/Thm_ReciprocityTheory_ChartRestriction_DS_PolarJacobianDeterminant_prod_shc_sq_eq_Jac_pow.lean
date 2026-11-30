-- Prove2me | Theorems.hex_38.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_PolarJacobianDeterminant_prod_shc_sq_eq_Jac_pow
-- name    : ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.prod_shc_sq_eq_Jac_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:56:24.024448+00:00
-- url     : https://prove2.me/theorems/38c412fd-f85f-5844-96d7-72c3db5e4d6a
-- title:
--   Polar Jacobian Determinant: prod shc sq eq Jac pow
-- statement:
--   The Polar Jacobian Determinant construction uses the prod shc sq eq Jac pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdShcSqEqJacPow.lean#L20-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdShcSqEqJacPow.lean#L20-L46

import Definitions.hex_a4.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPaHadApply
import Definitions.hex_5b.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ShcAdC
import Definitions.hex_bd.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPPos
import Definitions.hex_0d.hex_77.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdShcSqEqJacPow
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant

theorem ReciprocityTheory.ChartRestriction.DS.PolarJacobianDeterminant.prod_shc_sq_eq_Jac_pow {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    ∏ i, ∏ j, shc (pev z i - pev z j) ^ 2 = Jac z ^ 4 := by sorry
