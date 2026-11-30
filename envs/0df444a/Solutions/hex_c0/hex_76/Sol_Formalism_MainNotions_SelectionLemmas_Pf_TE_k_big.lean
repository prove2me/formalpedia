-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.TE.k_big
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:35.40683+00:00
-- url     : https://prove2.me/submissions/27990604-b59e-45e9-9439-7677bef6e591

import Definitions.hex_34.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SortGetDSpec
import Definitions.hex_6b.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_ThresholdPowerBoundOfCounts
import Definitions.hex_63.hex_e0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FourHundredSixteenLeA
import Theorems.hex_45.hex_00.Thm_Formalism_MainNotions_SelectionLemmas_Pf_TE_log_a_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.TE
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace Formalism.MainNotions.SelectionLemmas.Pf.T
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf.TE
theorem _root_.solution (hX : X.Hyp p K) (hk : 1088 ≤ X.Ck) : 1088 * (X.Ns : ℝ) ^ 2 ≤ ((r + K : ℕ) : ℝ) := by
  have hl := log_a_ge hX
  have hP1 := hX.P1
  have hN : (0 : ℝ) ≤ (X.Ns : ℝ) ^ 2 := by positivity
  have hC : (0 : ℝ) ≤ X.Ck := by linarith
  have h1 : 0 ≤ X.Ck * (X.Ns : ℝ) ^ 2 := mul_nonneg hC hN
  nlinarith [mul_le_mul_of_nonneg_left hl h1, mul_le_mul_of_nonneg_right hk hN]
end Formalism.MainNotions.SelectionLemmas.Pf.TE
