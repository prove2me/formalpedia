-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.lrepMapQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:06.816185+00:00
-- url     : https://prove2.me/submissions/dd99d5b4-4ec0-4704-8607-126b6ea7a8d1

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe
import Theorems.hex_2c.hex_01.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_mapOrthXQ
import Theorems.hex_b0.hex_10.Thm_PI_UnitaryGroupMassFormula_ScalEquivGen_fwdMemQ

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
variable {r : ℕ} {T' : E} {F' F'' : LFlag S r T'} {β : S.V ≃ₗ[E] S.V}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.UnitaryGroupMassFormula.ScalEquivGen
theorem _root_.solution (hA : IsAutLam S Λ β) (h : ∀ j, (Xflag F' j).map (β : S.V →ₗ[E] S.V) = Xflag F'' j)
    {x : S.V} (hx : x ∈ Lrep Λ F') : β x ∈ Lrep Λ F'' := by
  have hx1 : x ∈ Λ := hx.1
  have hx2 : x ∈ orth S (Xsp F') := hx.2
  show β x ∈ Λ ⊓ toO S (orth S (Xsp F''))
  exact Submodule.mem_inf.mpr ⟨fwdMemQ hA hx1, mapOrthXQ hA.1 h hx2⟩
end PI.UnitaryGroupMassFormula.ScalEquivGen
