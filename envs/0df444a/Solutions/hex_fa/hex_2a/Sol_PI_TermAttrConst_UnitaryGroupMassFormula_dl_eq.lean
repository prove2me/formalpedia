-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.dl_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:50:00.322977+00:00
-- url     : https://prove2.me/submissions/2bd93fc8-35ff-4cf1-b5cf-ffeef7051466

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_ec.hex_a3.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_leadMinorE_lower_mul
import Theorems.hex_a0.hex_63.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_leadMinorE_mul_upper
import Theorems.hex_5b.hex_00.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_zhat_factor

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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
variable {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) {F : LFlag S r T} {F₁ F₂ : LFlag S r T'}
    (h : DCRel Λ F F₁ F₂) (l : ℕ) : Formalism.MainNotions.S.Dl F.fl F₂.fl l = Formalism.MainNotions.S.Dl F.fl F₁.fl l := by
  obtain ⟨A, B, hA, hB, he⟩ := zhat_factor Λ h
  have : Formalism.MainNotions.S.Zhat F.fl F₂.fl = A * Formalism.MainNotions.S.Zhat F.fl F₁.fl * B := he
  unfold Formalism.MainNotions.S.Dl
  rw [this, leadMinorE_mul_upper _ _ hB, leadMinorE_lower_mul _ _ hA]
end PI.TermAttrConst.UnitaryGroupMassFormula
