-- Prove2me | Theorems.hex_01.hex_d0.Thm_ReciprocityTheory_ChartRestriction_DS_hasDerivAt_mexp_comm_add_bracket
-- name    : ReciprocityTheory.ChartRestriction.DS.hasDerivAt_mexp_comm_add_bracket
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:58:33.559026+00:00
-- url     : https://prove2.me/theorems/01d00455-422f-5d33-8b17-040cfce27d14
-- title:
--   DS: has Deriv At mexp comm add bracket
-- statement:
--   The DS construction uses the has Deriv At mexp comm add bracket property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HasDerivAtMexpCommAddBracket.lean#L82-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HasDerivAtMexpCommAddBracket.lean#L82-L85

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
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
open scoped Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false

theorem ReciprocityTheory.ChartRestriction.DS.hasDerivAt_mexp_comm_add_bracket (A V X : Matrix (Fin n) (Fin n) ℂ) (h : Commute A V) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (A + s • (V + (X * A - A * X))))
      (NormedSpace.exp A * V + (X * NormedSpace.exp A - NormedSpace.exp A * X)) 0 := by sorry
