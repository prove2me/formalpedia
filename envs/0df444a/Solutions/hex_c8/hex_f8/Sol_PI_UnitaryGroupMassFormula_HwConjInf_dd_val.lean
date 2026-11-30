-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.HwConjInf.dd_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:25:00.543149+00:00
-- url     : https://prove2.me/submissions/7fa86d32-c232-45fb-adfd-6dd0c9ddb89b

import Definitions.hex_a2.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GlueStep
import Definitions.hex_7e.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GLDense
import Definitions.hex_9d.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightConjugacy_GeneralLinearReduction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.HwConjInf
namespace PI.UnitaryGroupMassFormula.HwConjInf
theorem _root_.solution {n : ℕ} (c : Fin n → ℤ) (t : ℝ) :
    (dd c t).val = Matrix.diagonal fun i => Complex.exp ((c i : ℂ) * t) := rfl
end PI.UnitaryGroupMassFormula.HwConjInf
