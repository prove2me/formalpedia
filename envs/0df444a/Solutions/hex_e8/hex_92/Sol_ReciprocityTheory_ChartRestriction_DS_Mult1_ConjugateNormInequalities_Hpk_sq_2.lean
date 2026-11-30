-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities.Hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:24:19.124344+00:00
-- url     : https://prove2.me/submissions/ded41a33-3e85-41ae-8e2d-7d6bde0c5bdf

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_61.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairsA
import Theorems.hex_1c.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_Hpk_mulVec_mulVec
import Theorems.hex_a3.hex_aa.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_mat_eq_of_mulVec__5a4fab8a73ab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable (k r : ℕ)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
theorem _root_.solution : Hpk k r * Hpk k r = 1 :=
  mat_eq_of_mulVec' k r fun v => by rw [← Matrix.mulVec_mulVec, Hpk_mulVec_mulVec, Matrix.one_mulVec]
end ReciprocityTheory.ChartRestriction.DS.Mult1.ConjugateNormInequalities
