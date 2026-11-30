-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC.hasDerivAt_curveL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:37.831789+00:00
-- url     : https://prove2.me/submissions/37598165-8137-4c05-9ad8-8e1a8430270c

import Definitions.hex_0d.hex_20.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCA
import Definitions.hex_1d.hex_c5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JInvCCB
import Theorems.hex_1e.hex_04.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_InvCC_slope_curveL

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
open Formalism.REAL
open Filter Topology
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
theorem _root_.solution (g X : Mat k r) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (-((t : ℂ) • X)) * g) (-(X * g)) 0 := hasDerivAt_iff_tendsto_slope.mpr (slope_curveL g X)
end ReciprocityTheory.ChartRestriction.DS.Mult1.InvCC
