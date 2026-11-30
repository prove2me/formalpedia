-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.four_depth_lt_conductor_of_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:42.848052+00:00
-- url     : https://prove2.me/submissions/fb8d6425-cd64-49d3-b2c2-dd22adf921fe

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {K : Cst} {X : Dat} (hd : 2 * X.D1 K + X.N * X.kap1c ≤ X.Dp) (hc : 8 * (X.Dp + 1) ≤ X.cStar) :
    4 * X.D1 K < X.c4 := by
  have h1 : (0 : ℝ) ≤ (X.N : ℝ) * X.kap1c := by positivity
  have h2 : (8 : ℝ) * ((X.Dp : ℝ) + 1) ≤ X.cStar := by exact_mod_cast hc
  have h3 : (X.cStar : ℝ) ≤ X.c4 := by
    unfold Dat.c4
    push_cast
    have : (0 : ℝ) ≤ 2 * (X.N : ℝ) * X.ccl + 2 * (X.n' : ℝ) * X.ccl := by positivity
    linarith
  have h4 : (0 : ℝ) ≤ X.Dp := by positivity
  linarith
end Formalism.MainNotions.flipOneThree.Pf
