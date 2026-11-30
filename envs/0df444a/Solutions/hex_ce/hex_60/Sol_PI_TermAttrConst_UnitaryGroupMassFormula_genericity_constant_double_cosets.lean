-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.genericity_constant_double_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:50:40.00006+00:00
-- url     : https://prove2.me/submissions/a02a4997-f20e-437b-8d0d-9d2a3644dfc2

import Mathlib
import Definitions.hex_25.hex_9b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GeneratorMemLocalLatticeBackward
import Definitions.hex_95.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_RelevanceConstantDoubleCosets
import Definitions.hex_bc.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GenericityConstantDoubleCosets
import Theorems.hex_fc.hex_6a.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_genFun_gen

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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution : GenericityConstantDoubleCosets := by
  intro D u u' F0 Λ hΛ
  obtain ⟨-, ⟨-, -, hFl, hFc⟩, -⟩ := hΛ
  exact genFun_gen Λ (lf D F0) _ (gS D) hFl hFc fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩
end PI.TermAttrConst.UnitaryGroupMassFormula
