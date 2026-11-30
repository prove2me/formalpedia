-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.second_moment_of_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:25:22.845352+00:00
-- url     : https://prove2.me/submissions/595f24bf-c29b-411f-bce9-e9e48b9f0f78

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Theorems.hex_45.hex_fb.Thm_Formalism_MainNotions_flipOneThree_Pf_ccl_le_b
import Theorems.hex_b6.hex_7d.Thm_Formalism_MainNotions_flipOneThree_Pf_b_le_a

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
theorem _root_.solution {K : Cst} {CH : ℝ} (hCH : K.TLP ≤ CH) {X : Dat} (B : Base K CH X) : 2 * X.ccl ≤ 8 * X.a := by
  have h : (X.ccl : ℝ) ≤ X.a := le_trans (ccl_le_b hCH B) (b_le_a B)
  have h' : X.ccl ≤ X.a := by exact_mod_cast h
  omega
end Formalism.MainNotions.flipOneThree.Pf
