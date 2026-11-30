-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.genFun_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:41:37.367048+00:00
-- url     : https://prove2.me/submissions/745cac07-58a5-4336-94e8-af04d6e73bc5

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
import Theorems.hex_e1.hex_a5.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gen_fwd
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
set_option linter.style.haveILetI false
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T) (Pc : LFlag S r T' → Prop) (g : ℕ)
    (hFl : IsLift Λ F) (hFc : IsFixedConv Λ g F)
    (hPc : ∀ x, Pc x → IsLift Λ x ∧ IsAdmissible Λ g F x ∧ IsFixedConv Λ g x) :
    GenFun Λ F Pc g := by
  intro x y hxy
  have hxy' : DCRel Λ F x.1 y.1 := hxy
  obtain ⟨hxl, hxa, hxc⟩ := hPc x.1 x.2
  obtain ⟨hyl, hya, hyc⟩ := hPc y.1 y.2
  have hyx : DCRel Λ F y.1 x.1 := (dCRelEquivAll_holds E S r T T' Λ F).symm hxy'
  exact ⟨gen_fwd hFl hFc hxl hxc hyc hya hxy', gen_fwd hFl hFc hyl hyc hxc hxa hyx⟩
end PI.TermAttrConst.UnitaryGroupMassFormula
