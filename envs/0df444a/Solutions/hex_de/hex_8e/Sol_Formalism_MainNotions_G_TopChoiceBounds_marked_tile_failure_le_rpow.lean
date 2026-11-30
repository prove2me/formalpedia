-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.marked_tile_failure_le_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:10:52.930885+00:00
-- url     : https://prove2.me/submissions/1eb19017-acc3-449a-bc63-4c628636089a

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_82.hex_92.Thm_Formalism_MainNotions_G_TopChoiceBounds_marked_probability_bounds
import Theorems.hex_48.hex_b4.Thm_Formalism_MainNotions_G_TopChoiceBounds_scale_rpow_eq_exp
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions Finset
variable {D : D7} {L : SizeData₂ D}
open Formalism.G0
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution (s : Scale) (hδ : s.delta1 ≤ 1 / 10) :
    (1 - markedBound s.delta1 (rG s) (goodU s.delta1)) ^ (orbitSmallMultiplicity (rG s) (hG s) s.x) ≤ s.x ^ (-(hG s + 3)) := by
  obtain ⟨hm, hm1⟩ := marked_probability_bounds s.delta1 (rG s) (J.delta1_pos s) hδ
  set π0 : ℝ := (10 : ℝ) ^ (-((6 * rG s + 1 : ℕ) : ℤ)) with hπ
  have hπ0 : 0 < π0 := by positivity
  have hM : (hG s + 3) * Real.log s.x / π0 ≤ (orbitSmallMultiplicity (rG s) (hG s) s.x : ℝ) := Nat.le_ceil _
  rw [div_le_iff₀ hπ0] at hM
  unfold goodU
  calc (1 - markedBound s.delta1 (rG s) ⌈1 / s.delta1⌉₊) ^ (orbitSmallMultiplicity (rG s) (hG s) s.x)
      ≤ (Real.exp (-π0)) ^ (orbitSmallMultiplicity (rG s) (hG s) s.x) := by
        apply pow_le_pow_left₀ (by linarith)
        have := Real.add_one_le_exp (-π0)
        linarith
    _ = Real.exp ((orbitSmallMultiplicity (rG s) (hG s) s.x : ℝ) * (-π0)) := by rw [Real.exp_nat_mul]
    _ ≤ _ := by
        rw [scale_rpow_eq_exp]
        apply Real.exp_le_exp.2
        nlinarith
end Formalism.MainNotions.G.TopChoiceBounds
