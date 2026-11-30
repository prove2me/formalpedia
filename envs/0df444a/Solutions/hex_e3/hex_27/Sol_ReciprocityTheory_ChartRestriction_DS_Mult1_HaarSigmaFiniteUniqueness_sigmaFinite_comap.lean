-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness.sigmaFinite_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:43:18.660224+00:00
-- url     : https://prove2.me/submissions/aa2ff8b4-e8b9-4a2d-8a92-99b9e1b676a2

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
theorem _root_.solution (μ : Measure (Mt k r)) [SigmaFinite μ] :
    SigmaFinite (μ.comap (Subtype.val : Aset U → Mt k r)) := by
  refine SigmaFinite.of_map _ (mEmb (U := U)).measurable.aemeasurable ?_
  rw [(mEmb (U := U)).map_comap μ]
  infer_instance
end ReciprocityTheory.ChartRestriction.DS.Mult1.HaarSigmaFiniteUniqueness
