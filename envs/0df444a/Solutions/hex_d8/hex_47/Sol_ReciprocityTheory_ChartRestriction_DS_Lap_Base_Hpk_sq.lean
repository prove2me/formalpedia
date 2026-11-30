-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.Hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T06:17:02.593717+00:00
-- url     : https://prove2.me/submissions/2d0a64b3-0e1c-4975-9407-e0feb876b055

import Definitions.hex_90.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_EquivariantL2Space
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
import Definitions.hex_a4.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_NChart
import Theorems.hex_95.hex_6d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_flipB_flipB
import Theorems.hex_b8.hex_73.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_apply
import Theorems.hex_2a.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_sgnB_flip
import Theorems.hex_47.hex_b9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_Hpk_mul_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
open Matrix Formalism.QuantumDeterminants
open scoped Matrix.Norms.Operator
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  ext i j
  rw [Hpk_mul_apply, Hpk_apply, flipB_flipB, sgnB_flip, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    unfold sgnB
    split_ifs <;> norm_num
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
