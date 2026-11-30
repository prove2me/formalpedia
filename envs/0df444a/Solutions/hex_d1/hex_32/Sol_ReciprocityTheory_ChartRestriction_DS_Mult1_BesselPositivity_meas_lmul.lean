-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.meas_lmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:51:04.435059+00:00
-- url     : https://prove2.me/submissions/5b921705-3162-4a21-949b-c43eed144f94

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA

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
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (a : Mat k r) : Measurable (lmulM (k := k) (r := r) a) := by
  apply Continuous.measurable
  show Continuous fun x : Mat k r => a * x
  exact continuous_const.matrix_mul continuous_id
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
