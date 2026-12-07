-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability.muK_univ_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:56:05.548853+00:00
-- url     : https://prove2.me/submissions/f40a6747-7a3b-4665-b776-87ca91572f33

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_4b.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KinstSecondCountable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.CompactHaarProbability
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
theorem solution (ε : Fin n → Bool) : muK ε Set.univ ≠ ⊤ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
