-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.map_comap_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:37:05.550604+00:00
-- url     : https://prove2.me/submissions/53d726ef-6076-4f03-9237-46d86d7f705a

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_fe.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JHaarSFA
import Theorems.hex_e8.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_HaarSigmaFiniteUniqueness_mEmb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ} {U : Set (Mat k r)} [hU : Fact (IsClosedSubgroup U)]
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
theorem _root_.solution (μ : Measure (Mt k r)) (hc : μ (Aset U)ᶜ = 0) :
    (μ.comap (Subtype.val : Aset U → Mt k r)).map Subtype.val = μ := by
  rw [(mEmb (U := U)).map_comap μ]
  first | rw [Subtype.range_coe] | rw [Subtype.range_val] | skip
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hc)
end ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
