-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA.bt_in
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:08:17.660305+00:00
-- url     : https://prove2.me/submissions/81931f59-6360-41d7-8cb5-46b0cc97b47e

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_a0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JRepsA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
theorem _root_.solution (c : Fin r → ℂ) {j : Fin (2 * r + k + 1)} (hj : r ≤ j.val ∧ j.val ≤ r + k) :
    bt k r c j = 1 := by
  unfold bt; rw [dif_neg (by omega), dif_pos hj.2]
end ReciprocityTheory.ChartRestriction.DS.Mult1.RepsA
