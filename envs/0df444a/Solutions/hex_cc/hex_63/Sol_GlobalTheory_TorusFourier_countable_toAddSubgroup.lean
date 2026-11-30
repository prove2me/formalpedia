-- Prove2me | solution 1 for GlobalTheory.TorusFourier.countable_toAddSubgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:15:04.268586+00:00
-- url     : https://prove2.me/submissions/b3e5e090-757a-43f5-97f7-35e9c513ef16

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CountableOfIsAddFundamentalDomain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open MeasureTheory Complex Module
open scoped Pointwise
noncomputable section
open GlobalTheory.TorusFourier
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W] {μ : Measure W} [μ.IsAddHaarMeasure]
omit [MeasurableSpace W] [BorelSpace W]
namespace GlobalTheory.TorusFourier
theorem _root_.solution (L : Submodule ℤ W) [DiscreteTopology L] [IsZLattice ℝ L] :
    Countable L.toAddSubgroup := inferInstanceAs (Countable L)
end GlobalTheory.TorusFourier
