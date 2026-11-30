-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A.nh_entry_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:44:38.735718+00:00
-- url     : https://prove2.me/submissions/0e6a71ba-24bd-4793-b510-50ca9b3d9baf

import Definitions.hex_85.hex_47.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_OrbitIntegralAbsConvergent
import Definitions.hex_aa.hex_50.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_E0EqSingleNhFst
import Theorems.hex_20.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_iota_lst
import Theorems.hex_c5.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_iota_lst_row
import Theorems.hex_04.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_lift_sh
import Theorems.hex_60.hex_ca.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_row
import Theorems.hex_6a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_sh_ne_fst
import Theorems.hex_15.hex_1b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_S0_A_nh_sh_ne_lst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.S0 ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r' : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
theorem _root_.solution (x : HPar k r') (n' : Mat k r') (i : Fin (2 * r' + k + 1)) :
    (heis0 k r' x * ιLev k 1 r' n') (nhSh k r' i) (nhLst k r') = x.1 i := by
  rw [nh_row k r' x n' _ _ (nh_sh_ne_fst k r' i), nh_iota_lst, if_neg (nh_sh_ne_lst k r' i), nh_iota_lst_row,
    if_pos rfl, mul_one, zero_add, nh_lift_sh]
end ReciprocityTheory.ChartRestriction.DS.Mult1.S0.A
