-- Prove2me | Theorems.hex_47.hex_5c.Thm_ReciprocityTheory_ChartRestriction_DS_dot_rhoC_rhoHol
-- name    : ReciprocityTheory.ChartRestriction.DS.dot_rhoC_rhoHol
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:10:32.461796+00:00
-- url     : https://prove2.me/theorems/475c50b4-c69e-4379-bf41-878f65e01c95
-- title:
--   DS: dot rho C rho Hol
-- statement:
--   The DS construction uses the dot rho C rho Hol property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CARUnit.lean#L120-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TensorRepresentations/CARUnit.lean#L120-L121

import Definitions.hex_b1.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CsqDdPt
import Definitions.hex_31.hex_36.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_CasimirKKhwVec
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.dot_rhoC_rhoHol (ε : Fin n → Bool) : dot (rhoC ε) (rhoHol ε) = 0 := by sorry
