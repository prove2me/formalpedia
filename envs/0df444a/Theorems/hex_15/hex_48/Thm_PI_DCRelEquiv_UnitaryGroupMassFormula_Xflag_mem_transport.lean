-- Prove2me | Theorems.hex_15.hex_48.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_Xflag_mem_transport
-- name    : PI.DCRelEquiv.UnitaryGroupMassFormula.Xflag_mem_transport
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:26:50.141376+00:00
-- url     : https://prove2.me/theorems/15488030-b4bd-5a79-9bf5-e90845f07240
-- title:
--   Unitary Group Mass Formula: Xflag mem transport
-- statement:
--   The Unitary Group Mass Formula construction uses the Xflag mem transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RelativeEquivalence/DCRelEquivAllHolds.lean#L169-L172

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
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

theorem PI.DCRelEquiv.UnitaryGroupMassFormula.Xflag_mem_transport {F₁ F₂ : LFlag S r T} {g : S.V ≃ₗ[E] S.V}
    (hfr : ∀ a, frame F₂ a = g (frame F₁ a)) (j : ℕ) (v : S.V) :
    v ∈ Xflag F₂ j ↔ g.symm v ∈ Xflag F₁ j := by sorry
