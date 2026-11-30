-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.partialSum_root_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:10:56.980194+00:00
-- url     : https://prove2.me/submissions/faa484e2-8ed2-4edb-8f5d-193e8dca1768

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_04.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_SchPhiOneApply
import Mathlib
import Definitions.hex_c9.hex_ec.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_PartialSumRootNonneg
import Theorems.hex_f3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_sub
import Theorems.hex_a0.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_partialSum_single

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution {a b : Fin n} (hab : a < b) (k : ℕ) : 0 ≤ kirrPs k (root a b) := by
  have hv : a.val < b.val := hab
  rw [show root a b = Pi.single a (1 : ℝ) - Pi.single b 1 from rfl, partialSum_sub, partialSum_single, partialSum_single]
  split_ifs with h1 h2 h2
  · norm_num
  · norm_num
  · exfalso; omega
  · norm_num
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
