-- Prove2me | Theorems.hex_38.hex_1e.Thm_ReciprocityTheory_ChartRestriction_DS_quad_zero_of_support
-- name    : ReciprocityTheory.ChartRestriction.DS.quad_zero_of_support
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:01:04.516139+00:00
-- url     : https://prove2.me/theorems/381ec060-cff1-534a-b52a-9f194774cdd2
-- title:
--   DS: quad zero of support
-- statement:
--   The DS construction uses the quad zero of support property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L148-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PSpecB.lean#L148-L161

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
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

theorem ReciprocityTheory.ChartRestriction.DS.quad_zero_of_support {ε : Fin n → Bool} (z : PCoord ε → ℂ) (b : Bool) (v : Fin n → ℂ)
    (hv : ∀ j, ε j = b → v j = 0) : star v ⬝ᵥ (pmat z *ᵥ v) = 0 := by sorry
