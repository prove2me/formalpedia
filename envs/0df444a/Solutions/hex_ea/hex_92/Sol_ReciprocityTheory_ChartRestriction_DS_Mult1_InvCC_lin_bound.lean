-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.lin_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:00:42.746476+00:00
-- url     : https://prove2.me/submissions/3a3d0d65-40d0-4e49-9e5b-a9f5967da8e7

import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Definitions.hex_ff.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCC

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
open scoped ContDiff ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution (T : Mat k r →ₗ[ℝ] Mat k r) : ∃ C, ∀ z, ‖T z‖ ≤ C * ‖z‖ := by
  obtain ⟨C, -, hC⟩ := (LinearMap.toContinuousLinearMap T).isBoundedLinearMap.bound
  exact ⟨C, fun z => hC z⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
