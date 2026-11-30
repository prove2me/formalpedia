-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.BetaModX.hQ_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:26:30.904154+00:00
-- url     : https://prove2.me/submissions/f0d04e3d-8211-4119-97c3-0abc3c1bf5d2

import Mathlib
import Definitions.hex_5e.hex_af.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_MemOrth
import Definitions.hex_ec.hex_3a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaModuloX_HQTracePos
import Theorems.hex_36.hex_13.Thm_PI_UnitaryGroupMassFormula_BetaModX_hQ_mk
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.BetaModX
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.UnitaryGroupMassFormula.BetaModX
theorem _root_.solution {T' : E} (F' : LFlag S r T') (c : E) (hc : star c = c) : (hQ F' c).IsSymm := by
  have key : ∀ x y : Qt F', starRingEnd E (hQ F' c x y) = hQ F' c y x := by
    intro x y
    induction x using Submodule.Quotient.induction_on with
    | H a =>
    induction y using Submodule.Quotient.induction_on with
    | H b =>
    rw [hQ_mk, hQ_mk, hV_apply, hV_apply, map_add, map_mul, map_mul, S.herm.eq, S.herm.eq, S.herm.eq,
      starRingEnd_apply c, hc]
    ring
  first
    | exact key
    | exact ⟨key⟩
end PI.UnitaryGroupMassFormula.BetaModX
