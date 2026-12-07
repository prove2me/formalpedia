-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.numRho_cardR
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:45:00.987016+00:00
-- url     : https://prove2.me/submissions/5de48b36-7984-49c7-aa97-6bf0946aeec2

import Definitions.hex_3b.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_CasValK
import Definitions.hex_d6.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_NumRho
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
variable {ε : Fin n → Bool}
theorem solution (p : Fin n → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ c, if p c then (1 : ℝ) else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
