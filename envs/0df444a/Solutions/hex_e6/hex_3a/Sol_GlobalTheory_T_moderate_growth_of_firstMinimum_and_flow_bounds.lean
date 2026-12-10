-- Prove2me | solution 1 for GlobalTheory.T.moderate_growth_of_firstMinimum_and_flow_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T06:08:31.279497+00:00
-- url     : https://prove2.me/submissions/11165e21-2603-436d-9c29-e581d4897e83

import Mathlib
import Definitions.hex_02.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBounds
import Definitions.hex_b1.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrbitThickSt
import Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModerateGrowthOfFirstMinimumAndFlowBoundsStatement
import Theorems.hex_3b.hex_0d.Thm_GlobalTheory_CuspDescent_moderate_of_stepBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CuspFrom
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : FlowMajSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (w : ℝ) (φ : Frame X.Ψ r → ℝ), 0 ≤ w → (∀ x ∈ X.dom, 0 ≤ φ x) → ThickBdd X φ → StepBound X w φ → ∃ C A : ℝ, ∀ x ∈ X.dom, φ x ≤ C * X.la1 x ^ (-(A * w)) := by
  first | exact @GlobalTheory.CuspDescent.moderate_of_stepBound | exact GlobalTheory.CuspDescent.moderate_of_stepBound | (intros; apply GlobalTheory.CuspDescent.moderate_of_stepBound <;> assumption)
end _root_.GlobalTheory.T
