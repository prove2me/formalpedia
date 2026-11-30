-- Prove2me | Theorems.hex_1b.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_detP
-- name    : ReciprocityTheory.ChartRestriction.DS.detP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:07:33.874366+00:00
-- url     : https://prove2.me/theorems/1b85e5a2-3766-4da8-a321-534715ea36db
-- title:
--   DS: det P
-- statement:
--   The DS construction uses the det P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdShcSqEqJacPow.lean#L57-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ProdShcSqEqJacPow.lean#L57-L67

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

theorem ReciprocityTheory.ChartRestriction.DS.detP {ε : Fin n → Bool} (y : PCoord ε → ℂ) :
    LinearMap.det ((fderiv ℝ (shcAdC y) 0 : (PCoord ε → ℂ) →L[ℝ] (PCoord ε → ℂ)) :
      (PCoord ε → ℂ) →ₗ[ℝ] (PCoord ε → ℂ)) = Jac y := by sorry
