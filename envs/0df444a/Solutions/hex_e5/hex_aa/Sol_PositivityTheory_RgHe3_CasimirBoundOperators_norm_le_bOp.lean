-- Prove2me | solution 1 for PositivityTheory.RgHe3.CasimirBoundOperators.norm_le_bOp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:24:20.491972+00:00
-- url     : https://prove2.me/submissions/162116d1-35ba-40eb-b4d4-c49def9263bf

import Definitions.hex_98.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Commutant
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_66.hex_e8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirAlgebra_MulMulSubMulMulEqAdd
import Definitions.hex_aa.hex_a3.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_RealInnerProducts_CasimirBoundOfInputs
import Theorems.hex_95.hex_36.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_re_inner_le
import Theorems.hex_16.hex_78.Thm_PositivityTheory_RgHe3_CasimirBoundOperators_bOp_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CasimirBoundOperators
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
variable {Ω : Module.End ℂ M}
namespace PositivityTheory.RgHe3.CasimirBoundOperators
theorem _root_.solution (hΩ : ∀ x y, ⟪Ω x, y⟫_ℂ = ⟪x, Ω y⟫_ℂ) (κ R : ℝ) (x : M) : ‖x‖ ≤ ‖bOp Ω κ R x‖ := by
  have h1 := bOp_re hΩ κ R x
  have h2 := re_inner_le (bOp Ω κ R x) x
  have h3 : 0 ≤ (R ^ 2)⁻¹ * ‖uOp Ω κ x‖ ^ 2 := by positivity
  have h4 := norm_nonneg x
  have h5 := norm_nonneg (bOp Ω κ R x)
  nlinarith
end PositivityTheory.RgHe3.CasimirBoundOperators
