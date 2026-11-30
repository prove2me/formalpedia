-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.rde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:20:20.669131+00:00
-- url     : https://prove2.me/submissions/455f378e-b1b0-45d0-8b1f-6826fcbbddab

import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds
import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_e1.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TwoHundredLeRadius
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (CH CH1 N1 La La' k r : ℝ) (hCH1 : 0 ≤ CH1) (hCH : 2 * CH1 + 1 ≤ CH) (hN1 : 1 ≤ N1) (hLa : 1 ≤ La)
    (h2 : La' ≤ 2 * La) (hk : 0 < k) : CH1 * N1 * La' / k + r + 1 / k ≤ CH * N1 * La / k + r := by
  have h1 : CH1 * N1 * La' + 1 ≤ CH * N1 * La := by
    have a1 : CH1 * N1 * La' ≤ CH1 * N1 * (2 * La) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have a2 : 1 ≤ N1 * La := one_le_mul_of_one_le_of_one_le hN1 hLa
    have a3 : (2 * CH1 + 1) * (N1 * La) ≤ CH * (N1 * La) := mul_le_mul_of_nonneg_right hCH (by linarith)
    nlinarith
  have := div_le_div_of_nonneg_right h1 hk.le
  have e : (CH1 * N1 * La' + 1) / k = CH1 * N1 * La' / k + 1 / k := add_div _ _ _
  linarith
end Formalism.MainNotions.flipOneThree.Pf
