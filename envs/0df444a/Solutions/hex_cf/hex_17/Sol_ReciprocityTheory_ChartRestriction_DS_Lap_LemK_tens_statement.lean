-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.tens_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:22:22.349854+00:00
-- url     : https://prove2.me/submissions/6c2c7dc2-afe0-4f6e-9c4d-5100292fa49b

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_ff.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CasimirTensVd
import Theorems.hex_83.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_isGlRep_tensV
import Theorems.hex_bc.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_isGlRep_tensVd
import Theorems.hex_33.hex_ab.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensV__679632cf980c
import Theorems.hex_68.hex_81.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TensK_casimir_tensVd__d4198a64e971

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS Finset
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (n : ℕ) : TensStatement n := by
  intro M _ _ E hE
  exact ⟨TensK.isGlRep_tensV E hE, TensK.isGlRep_tensVd E hE, TensK.casimir_tensV' E, TensK.casimir_tensVd' E⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
