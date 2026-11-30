-- Prove2me | solution 1 for Formalism.MainNotions.J.badOrb_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:59:26.287688+00:00
-- url     : https://prove2.me/submissions/fe576b3a-3bcb-4d44-a853-ab25a36461cd

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Theorems.hex_51.hex_16.Thm_Formalism_MainNotions_J_frobenius_step_large_order

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (X : Inst D L) {p : ℕ} (hp : IsResidueClassZero D p) (t : HH D) :
    BadOrb X (hP D p) t D.host.TT ↔ ¬ Good X p (X.bs (stepP D p) t) := by
  rw [frobenius_step_large_order hp]
  try exact Iff.rfl
end Formalism.MainNotions.J
