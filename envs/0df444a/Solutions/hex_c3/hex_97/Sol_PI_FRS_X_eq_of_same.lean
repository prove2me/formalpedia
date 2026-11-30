-- Prove2me | solution 1 for PI.FRS.X_eq_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:38:47.355438+00:00
-- url     : https://prove2.me/submissions/49cf5daa-4336-4347-9c9d-4cf577998584

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Theorems.hex_cd.hex_72.Thm_PI_FRS_Xa_r
import Theorems.hex_96.hex_a3.Thm_PI_FRS_Xa_eq_of_same

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E)
    (hs : SameFlag F F' c) : F'.X = F.X := by
  rw [← Xa_r, ← Xa_r]
  exact Xa_eq_of_same F F' c hs r le_rfl
end PI.FRS
