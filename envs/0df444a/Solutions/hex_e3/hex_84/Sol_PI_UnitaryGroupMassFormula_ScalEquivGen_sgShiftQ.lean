-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalEquivGen.sgShiftQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:29:31.137372+00:00
-- url     : https://prove2.me/submissions/44eafb7f-c498-4e7c-a658-cf24c2690b54

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_aa.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BetaUniqueness_GramNondeg
import Definitions.hex_f8.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGeneral_ScalarFactorEqOneOfLe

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
theorem _root_.solution {y y' u u' : S.V} {al al' : E} (h : SgRel F F' y y' al al') (hu : y - u ∈ Xsp F)
    (hu' : u' - y' ∈ Xsp F') : SgRel F F' u u' al al' := by
  obtain ⟨x, hx, x', hx', e⟩ := h
  refine ⟨x - (y - u), (Xsp F).sub_mem hx hu, x' - (u' - y'), (Xsp F').sub_mem hx' hu', ?_⟩
  have e' : u - u' = (y - y') - (y - u) - (u' - y') := by abel
  rw [e', e]
  abel
end PI.UnitaryGroupMassFormula.ScalEquivGen
