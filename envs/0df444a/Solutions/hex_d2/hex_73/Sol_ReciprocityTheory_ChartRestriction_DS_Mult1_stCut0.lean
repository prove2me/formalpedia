-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stCut0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:14:58.07235+00:00
-- url     : https://prove2.me/submissions/3b439d94-2425-4657-9a02-72f8e7628410

import Definitions.hex_c4.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StCut1p
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_c1.hex_b0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_IsTestGTranslate
import Theorems.hex_81.hex_a1.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Cut0Aux_isTestG_translate
import Theorems.hex_0a.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_Cut0Aux_sigInt_translate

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StCut0 := by
  intro k r Wp _ _ _ D X g hg v hv
  obtain ⟨φ, hφ, rfl⟩ := hv
  exact ⟨fun y => φ (g⁻¹ * y), Cut0Aux.isTestG_translate hg hφ, (Cut0Aux.sigInt_translate D X hg φ).symm⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1
