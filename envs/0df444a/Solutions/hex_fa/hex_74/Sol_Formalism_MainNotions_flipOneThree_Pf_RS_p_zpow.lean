-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RS.p_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:51.520536+00:00
-- url     : https://prove2.me/submissions/e6409e8b-ebda-4de9-9be7-1edc378421ec

import Definitions.hex_fc.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorsLEOfIndex
import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_45.hex_07.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_eq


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
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RS
theorem _root_.solution (z : ℤ) : (p : R.Kf) ^ z = algebraMap R.O R.Kf R.w ^ (2 * z) := by
  rw [R.p_eq, ← zpow_natCast, ← zpow_mul]
  norm_num
end RS
end Formalism.MainNotions.flipOneThree.Pf
