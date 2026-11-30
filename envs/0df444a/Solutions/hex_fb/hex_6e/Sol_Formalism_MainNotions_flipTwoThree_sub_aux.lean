-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.sub_aux
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:45.740142+00:00
-- url     : https://prove2.me/submissions/bad7fc66-a4c1-4416-9cf9-4e5536860cd2

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (R : Ranks) (j : ℕ) :
    0 ≤ (R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((R.t : ℝ) + 1) / 2 ∧
    (j < R.m → (R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((R.t : ℝ) + 1) / 2 ≤ R.N R.m) := by
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hk0 : (0 : ℝ) ≤ R.k := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ (R.t : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1) - 1 := by linarith
  constructor
  · nlinarith [mul_nonneg h2 ht]
  · intro hj
    have hjm : (j : ℝ) + 1 ≤ R.m := by exact_mod_cast hj
    have hA : (0 : ℝ) ≤ 2 * (R.m : ℝ) - (2 * ((j : ℝ) + 1) - 1) := by linarith
    rw [Ranks.N]
    push_cast
    nlinarith [mul_nonneg hA ht]
end Formalism.MainNotions.flipTwoThree
