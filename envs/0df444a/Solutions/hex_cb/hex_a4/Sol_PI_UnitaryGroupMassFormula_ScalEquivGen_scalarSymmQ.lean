-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.scalarSymmQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:38:59.00473+00:00
-- url     : https://prove2.me/submissions/0b437bf9-b6d6-4d86-a78b-5b518e5b8b56

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_90.hex_4a.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapXQ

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
variable {Λ : Submodule (𝓞 E) S.V} {r : ℕ} {T T' : E} {F : LFlag S r T}
  {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hX : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    (hS : IsScalar Λ F F' F'' β) : IsScalar Λ F F'' F' β.symm := by
  intro y1 hy1 y2 hy2 y1' hy1' y2'' hy2'' h12 h21 al al'
  have a : y2 - y1 ∈ Xsp F := by
    rw [← neg_sub]
    exact neg_mem h12
  have b : y1' - β y2'' ∈ Xsp F'' := by
    have e : y1' - β y2'' = -(β (y2'' - β.symm y1')) := by
      rw [map_sub, LinearEquiv.apply_symm_apply]
      abel
    rw [e]
    exact neg_mem (mapXQ hX h21)
  exact (hS y2 hy2 y1 hy1 y2'' hy2'' y1' hy1' a b al al').symm
end PI.UnitaryGroupMassFormula.ScalEquivGen
