-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.smc_cpart1_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:17:09.856775+00:00
-- url     : https://prove2.me/submissions/34761972-cd6e-4c13-85ba-c5b62920c5e3

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
import Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
import Theorems.hex_16.hex_25.Thm_Formalism_REAL_p0auxiliary_cpart1_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (Z W : Matrix (Fin n) (Fin n) ℂ) :
    S7.cpart1 ε (Z + W) = S7.cpart1 ε Z + S7.cpart1 ε W := Formalism.REAL.p0auxiliary_cpart1_add ε Z W
end ReciprocityTheory.ChartRestriction.DS
