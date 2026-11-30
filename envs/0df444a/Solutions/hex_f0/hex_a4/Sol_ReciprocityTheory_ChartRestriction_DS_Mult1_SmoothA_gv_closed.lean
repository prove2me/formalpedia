-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.gv_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:10:29.77885+00:00
-- url     : https://prove2.me/submissions/64477e1f-e701-47bf-b800-7ba6c5542ca4

import Definitions.hex_f4.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDefs
import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution : IsClosed (GV k r) := by
  show IsClosed {g : Mat k r | gᴴ * Hpk k r * g = Hpk k r}
  first
  | exact isClosed_eq ((continuous_id.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul
      continuous_id) continuous_const
  | (apply isClosed_eq _ continuous_const; fun_prop)
  | (apply isClosed_eq _ continuous_const; continuity)
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
