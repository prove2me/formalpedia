-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA.exp_neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:07:57.756311+00:00
-- url     : https://prove2.me/submissions/8ac83dfb-648b-4fe4-ae49-45cf767350fb

import Definitions.hex_77.hex_7e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothA
import Definitions.hex_10.hex_4c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JSmoothB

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
theorem _root_.solution (Y : Mat k r) (t : ℝ) (y : Mat k r) :
    NormedSpace.exp ((-t) • Y) * (NormedSpace.exp (t • Y) * y) = y := by
  rw [← Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _
    ((Commute.refl Y).smul_left _ |>.smul_right _), ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero, Matrix.one_mul]
end ReciprocityTheory.ChartRestriction.DS.Mult1.SmoothA
