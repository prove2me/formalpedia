-- Prove2me | solution 1 for Formalism.FG.functional_equation_subst_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T12:13:28.632751+00:00
-- url     : https://prove2.me/submissions/24c71025-aa17-484c-922b-c77f50f21bb2

import Definitions.hex_a4.hex_b8.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_IntegralSubstVector
import Definitions.hex_cf.hex_18.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_SigmaNormLeOne
import Definitions.hex_d6.hex_77.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_MemSpanOfNormLe
import Definitions.hex_40.hex_18.Def_Formalism_TorsionNormIteration_InverseIntegralClasses_NormSigmaLeOne
import Definitions.hex_ca.hex_84.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_CoeffV
import Definitions.hex_59.hex_a7.Def_Lemmata_MultivariateIntegrals_IntegralMv
import Definitions.hex_07.hex_67.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_FunctionalEquationSubstVector
import Theorems.hex_75.hex_2e.Thm_Formalism_FG_FunEqSubstV_of
import Theorems.hex_e1.hex_c4.Thm_Formalism_FG_coeff_bound_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
universe u v w
namespace Formalism.FG
theorem _root_.solution : Formalism.FG.FunEqSubstV.{u, v, w} :=
  Formalism.FG.FunEqSubstV_of Formalism.FG.coeff_bound_vector.{u, v, v}
end Formalism.FG
