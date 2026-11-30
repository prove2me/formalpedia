-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.iotaSymmQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:56:57.333333+00:00
-- url     : https://prove2.me/submissions/7e0e9036-90a4-41ef-8eaf-d156e68d7e23

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_ad.hex_1f.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_XflagSymmQ
import Theorems.hex_a2.hex_0c.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_autSymmQ
import Theorems.hex_c3.hex_38.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_lrepMapQ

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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalEquivGen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
variable {Λ : Submodule (𝓞 E) S.V} {r g : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' F''' : LFlag S r T'} {β γ : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hA : IsAutLam S Λ β) (hX : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    (hI : IotaCompat Λ F F' F'' β g) : IotaCompat Λ F F'' F' β.symm g := by
  intro x hx l hl
  have h0 := hI (β.symm x) (lrepMapQ (autSymmQ hA) (XflagSymmQ hX) hx) l hl
  rw [LinearEquiv.apply_symm_apply] at h0
  exact h0.symm
end PI.UnitaryGroupMassFormula.ScalEquivGen
