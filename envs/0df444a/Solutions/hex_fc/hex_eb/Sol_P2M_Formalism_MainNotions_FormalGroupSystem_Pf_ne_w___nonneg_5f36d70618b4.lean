-- Prove2me | solution 1 for P2M_Formalism_MainNotions_FormalGroupSystem_Pf_ne_w___nonneg_5f36d70618b4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:18:22.218307+00:00
-- url     : https://prove2.me/submissions/f873d5e5-694f-4309-b757-147549d6914f

import Definitions.hex_6f.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundSmallPrimes
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_e6.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PriceBoundLargePrimes
import Theorems.hex_73.hex_42.Thm_Formalism_BasicNotions_Scale_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_ef.hex_b4.Thm_P2M_Formalism_BasicNotions_Scale_b__pos_5d75e43c1a7c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.BasicNotions Finset
variable {D : Formalism.BasicNotions.D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution : 0 ≤ L.sc.w'' D.R.n := by
  unfold Scale.w''
  exact div_nonneg L.sc.b'_pos.le (mul_nonneg L.sc.x_pos.le (Nat.cast_nonneg _))
end Formalism.MainNotions.FormalGroupSystem.Pf
