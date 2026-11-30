-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.Xsp_mem_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:14.065362+00:00
-- url     : https://prove2.me/submissions/dbabee48-043a-4e35-a2be-ef43fdc999d2

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_92.hex_db.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xsp_transport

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
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution {F₁ F₂ : LFlag S r T} {g : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (v : S.V) :
    v ∈ Xsp F₂ ↔ g.symm v ∈ Xsp F₁ := by
  rw [Xsp_transport hfr, Submodule.mem_map_equiv]
end PI.DCRelEquiv.UnitaryGroupMassFormula
