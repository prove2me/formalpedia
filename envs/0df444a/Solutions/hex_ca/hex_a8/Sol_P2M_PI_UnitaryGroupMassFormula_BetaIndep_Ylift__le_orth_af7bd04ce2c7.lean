-- Prove2me | solution 1 for P2M_PI_UnitaryGroupMassFormula_BetaIndep_Ylift__le_orth_af7bd04ce2c7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:03:07.538149+00:00
-- url     : https://prove2.me/submissions/9ceec51a-ec7b-4e9c-9d7b-e3d7109fa487

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_fd.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_Lemmas
import Definitions.hex_79.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaIndependence_YliftLeOrth
import Theorems.hex_4c.hex_7f.Thm_PI_UnitaryGroupMassFormula_BetaIndep_orth_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaIndep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaIndep
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {T T' : E}
    (F : LFlag S r T) (F' : LFlag S r T') : Ylift' Λ F F' ≤ orth S (Xsp F') := by
  intro v hv
  have hX : Xsp F' ≤ Xplus F' := (le_sup_left : F'.fl.X ≤ F'.fl.X ⊔ Submodule.span E {F'.fl.z})
  exact orth_anti hX hv.2
end PI.UnitaryGroupMassFormula.BetaIndep
