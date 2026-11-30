-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfMatFull_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T22:07:41.892076+00:00
-- url     : https://prove2.me/submissions/2dfabaa7-8dce-419e-b552-e042dddaf7dd

import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_99.hex_73.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockB
import Theorems.hex_2b.hex_29.Thm_ReciprocityTheory_ChartRestriction_DS_lf_toMatrix_cp
import Theorems.hex_31.hex_82.Thm_ReciprocityTheory_ChartRestriction_DS_lf_toMatrix_cm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) : lfMatFull ε a b =
    if ε a = true ∧ ε b = true then ∑ x ∈ minusIdx ε, lfP a x * (lfP b x)ᵀ
    else if ε a = false ∧ ε b = false then -∑ i ∈ plusIdx ε, lfP i b * (lfP i a)ᵀ
    else 0 := by
  unfold lfMatFull sgE
  split_ifs <;> simp only [map_sum, map_neg, map_zero, LinearMap.toMatrix_mul, lf_toMatrix_cp, lf_toMatrix_cm]
end ReciprocityTheory.ChartRestriction.DS
