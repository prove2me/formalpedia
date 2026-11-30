-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.cellFun_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:12.483821+00:00
-- url     : https://prove2.me/submissions/1b85df0f-03c2-40d6-abda-8c08733621c4

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUpUniMulAlt
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Theorems.hex_5b.hex_00.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_zhat_factor
import Theorems.hex_22.hex_68.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_cell_step
import Theorems.hex_3a.hex_6e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_dCRelEquivAll_holds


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
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (P : LFlag S r T' → Prop) :
    CellFun Λ F P := by
  intro x y h w
  have h' : DCRel Λ F x.1 y.1 := h
  have hs : DCRel Λ F y.1 x.1 := (dCRelEquivAll_holds E S r T T' Λ F).symm h'
  obtain ⟨A, B, hA, hB, he⟩ := zhat_factor Λ h'
  obtain ⟨A', B', hA', hB', he'⟩ := zhat_factor Λ hs
  exact ⟨cell_step hA hB he w, cell_step hA' hB' he' w⟩
end PI.TermAttrConst.UnitaryGroupMassFormula
