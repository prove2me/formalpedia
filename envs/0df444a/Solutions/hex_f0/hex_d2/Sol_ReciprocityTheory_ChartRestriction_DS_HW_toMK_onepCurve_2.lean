-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.HW.toMK_onepCurve
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:16:48.447125+00:00
-- url     : https://prove2.me/submissions/97968f76-8bc5-45ba-9b91-7fb10494956e

import Definitions.hex_1b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiExistsStatement
import Definitions.hex_59.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OneParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inK ε X) (t : ℝ) :
    toMK (onepCurve ε hX t) = NormedSpace.exp ((t : ℂ) • X) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
